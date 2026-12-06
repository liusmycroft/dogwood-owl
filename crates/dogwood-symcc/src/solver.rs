use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Stdio;

use cedar_policy_symcc::solver::{Decision, DecisionWithModel, LocalSolver, Solver, SolverError};
use cedar_policy_symcc::{Asserts, CedarSymCompiler, ResetMode, SymEnv};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader, BufWriter};
use tokio::process::{Child, ChildStderr, ChildStdin, ChildStdout, Command};

use crate::config::{AnalysisConfig, Error, Result};
use crate::sexpr::{
    CedarScriptIndex, TopLevelItem, filter_model_for_symcc, index_cedar_items,
    parse_get_value_pairs, parse_single_sexpr, parse_smt_items,
};

const HOMEBREW_CVC5_FALLBACK: &str = "/opt/homebrew/bin/cvc5";

/// `JoinedProxySolver` 跨块重命名时必须原样保留的共享前言内置扩展 ADT 符号（落实 m-3）。
pub const RESERVED_SMT_SYMBOLS: &[&str] = &[
    "Option",
    "none",
    "some",
    "val",
    "Decimal",
    "decimalVal",
    "IPAddr",
    "V4",
    "V6",
    "addrV4",
    "prefixV4",
    "addrV6",
    "prefixV6",
    "Datetime",
    "datetimeVal",
    "Duration",
    "durationVal",
];

/// Dogwood 扩展断言使用的保留符号前缀，避免与 `tN`/`fN`/`RN`/`EN` 冲突。
pub const DOGWOOD_EXT_PREFIX: &str = "dw_q";

/// 注入到 Cedar 断言中的新鲜类型锚变量前缀。
pub const DOGWOOD_ANCHOR_PREFIX: &str = "dw_anchor_";

/// 长驻 `cvc5` 进程启动参数契约（落实 M-2 护栏：`--tlimit-per` 与 `kill_on_drop(true)`）。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cvc5ProcessConfig {
    pub binary_path: PathBuf,
    pub timeout_ms: u64,
    pub produce_models: bool,
    pub produce_unsat_assumptions: bool,
}

impl Cvc5ProcessConfig {
    /// 从 `AnalysisConfig` 解析 `cvc5` 路径并生成长驻进程配置。
    pub fn from_analysis_config(config: &AnalysisConfig) -> Result<Self> {
        let binary_path = resolve_cvc5_path(config.cvc5_path.as_deref())?;
        Ok(Self {
            binary_path,
            timeout_ms: config.solver_timeout_ms,
            produce_models: true,
            produce_unsat_assumptions: true,
        })
    }

    /// 构造带 `--lang smt`、`--tlimit-per` 和 `kill_on_drop(true)` 的子进程命令。
    pub fn build_command(&self) -> Command {
        let tlimit_per = format!("--tlimit-per={}", self.timeout_ms);
        let mut cmd = Command::new(&self.binary_path);
        cmd.kill_on_drop(true).args(["--lang", "smt", &tlimit_per]);
        cmd
    }

    /// 启动标准 `cedar-policy-symcc` `LocalSolver`（供纯 Cedar / 基础单测路径直接复用）。
    pub fn spawn_local_solver(&self) -> Result<LocalSolver> {
        let mut cmd = self.build_command();
        let solver =
            LocalSolver::from_command(&mut cmd).map_err(cedar_policy_symcc::err::Error::from)?;
        Ok(solver)
    }
}

/// 单个查询帧的扩展 SMT 载荷描述符（用于锚定校验、同帧 `get-value` 与假设核提取）。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SmtFrame {
    pub frame_id: u64,
    /// 为防常量短路注入的新鲜类型锚变量名列表。
    pub fresh_anchors: Vec<String>,
    /// 追加到 Cedar 前缀之后的 Dogwood SMT-LIB2 声明与断言。
    pub extension_script: Vec<String>,
    /// SAT 后必须在同帧通过 `(get-value (...))` 提取的见证符号。
    pub value_queries: Vec<String>,
    /// 用于 `check-sat-assuming` 的布尔假设字面量。
    pub assumptions: Vec<String>,
}

/// 同帧提取结果。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProxyCheckResult {
    Unsat {
        unsat_assumptions: Vec<String>,
    },
    Sat {
        filtered_cedar_model: String,
        extracted_values: Vec<(String, String)>,
    },
    Unknown {
        reason: String,
    },
}

/// 由 `CedarSymCompiler` 捕获的单块 Cedar SMT-LIB2 脚本及解析索引。
#[derive(Debug, Clone)]
pub struct CapturedCedarBlock {
    pub raw_script: String,
    pub items: Vec<TopLevelItem>,
    pub index: CedarScriptIndex,
    /// 若 `symcc` 检测到断言字面假而短路 UNSAT，则为 `true`。
    pub short_circuited_unsat: bool,
}

/// 仅捕获 `CedarSymCompiler` 输出字节流的轻量 `Solver` 实现（零进程开销）。
#[derive(Debug, Default)]
struct CaptureSolver {
    buf: Vec<u8>,
    invoked: bool,
}

impl Solver for CaptureSolver {
    fn smtlib_input(&mut self) -> &mut (dyn tokio::io::AsyncWrite + Unpin + Send) {
        &mut self.buf
    }

    async fn enable_models(&mut self) -> std::result::Result<(), SolverError> {
        Ok(())
    }

    async fn check_sat(&mut self) -> std::result::Result<Decision, SolverError> {
        self.invoked = true;
        Ok(Decision::Unknown)
    }

    async fn check_sat_with_model(&mut self) -> std::result::Result<DecisionWithModel, SolverError> {
        self.invoked = true;
        Ok(DecisionWithModel::Unknown)
    }
}

/// 借助 `CedarSymCompiler::check_unsat_raw` 无侵入捕获 Cedar 编码器的完整 SMT-LIB2 块。
pub async fn capture_cedar_block(
    asserts: Asserts,
    symenv: &SymEnv,
) -> Result<CapturedCedarBlock> {
    let mut compiler =
        CedarSymCompiler::new(CaptureSolver::default())?.with_reset_mode(ResetMode::Comment);
    match compiler.check_unsat_raw(asserts, symenv).await {
        Ok(true) => Ok(CapturedCedarBlock {
            raw_script: String::new(),
            items: Vec::new(),
            index: CedarScriptIndex::default(),
            short_circuited_unsat: true,
        }),
        Ok(false) => Err(Error::Serialization(
            "Cedar 断言发生恒真短路，调用方必须注入新鲜布尔锚防止跳过编码".into(),
        )),
        Err(cedar_policy_symcc::err::Error::SolverUnknown) => {
            let raw_script = String::from_utf8(std::mem::take(&mut compiler.solver_mut().buf))
                .map_err(|e| Error::Serialization(format!("Cedar SMT 非 UTF-8: {e}")))?;
            let items = parse_smt_items(&raw_script)?;
            let index = index_cedar_items(&items);
            Ok(CapturedCedarBlock {
                raw_script,
                items,
                index,
                short_circuited_unsat: false,
            })
        }
        Err(err) => Err(err.into()),
    }
}

/// 长驻 `cvc5` 交互进程会话。
#[derive(Debug)]
struct Cvc5Session {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    _stderr: BufReader<ChildStderr>,
}

impl Cvc5Session {
    fn spawn(cfg: &Cvc5ProcessConfig) -> Result<Self> {
        let mut cmd = cfg.build_command();
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| Error::SolverNotFound(format!("启动 cvc5 失败: {e}")))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| Error::SolverNotFound("无法获取 cvc5 stdin".into()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| Error::SolverNotFound("无法获取 cvc5 stdout".into()))?;
        let stderr = child
            .stderr
            .take()
            .ok_or_else(|| Error::SolverNotFound("无法获取 cvc5 stderr".into()))?;
        Ok(Self {
            child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
            _stderr: BufReader::new(stderr),
        })
    }

    async fn send_all(&mut self, text: &str) -> std::result::Result<(), SolverError> {
        if let Some(status) = self.child.try_wait()? {
            return Err(SolverError::Solver(format!(
                "cvc5 进程意外退出: {:?}",
                status.code()
            )));
        }
        self.stdin.write_all(text.as_bytes()).await?;
        self.stdin.flush().await?;
        Ok(())
    }

    /// 读取一条完整响应（单个原子词或括号配平的多行 S-表达式）。
    async fn read_balanced_response(&mut self) -> std::result::Result<String, SolverError> {
        let mut buf = String::new();
        let mut depth: i32 = 0;
        let mut started = false;
        let mut in_str = false;
        let mut in_quoted = false;

        loop {
            let start_len = buf.len();
            let n = self.stdout.read_line(&mut buf).await?;
            if n == 0 {
                return Err(SolverError::Solver("cvc5 输出意外 EOF".into()));
            }
            let line = &buf[start_len..];
            let bytes = line.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let b = bytes[i];
                if in_str {
                    if b == b'"' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                            i += 2;
                            continue;
                        }
                        in_str = false;
                    }
                    i += 1;
                    continue;
                }
                if in_quoted {
                    if b == b'|' {
                        in_quoted = false;
                    }
                    i += 1;
                    continue;
                }
                match b {
                    b';' => break,
                    b'"' => {
                        started = true;
                        in_str = true;
                    }
                    b'|' => {
                        started = true;
                        in_quoted = true;
                    }
                    b'(' => {
                        started = true;
                        depth += 1;
                    }
                    b')' => {
                        depth -= 1;
                    }
                    c if !c.is_ascii_whitespace() => {
                        started = true;
                    }
                    _ => {}
                }
                i += 1;
            }
            if started && !in_str && !in_quoted && depth <= 0 {
                break;
            }
        }
        Ok(buf)
    }

    async fn kill(&mut self) {
        let _ = self.child.kill().await;
    }
}

/// 零 fork 流式 SMT-LIB2 拦截代理，实现 `cedar_policy_symcc::solver::Solver`。
///
/// 协议不变量：
/// 1. 在 `check_unsat_raw` 前注入新鲜类型锚与布尔真锚，防止恒真 Cedar 断言短路跳过回调；
/// 2. 缓冲 Cedar 前缀并保留 `RESERVED_SMT_SYMBOLS`，以 `DOGWOOD_EXT_PREFIX` 命名扩展符号；
/// 3. 单次 `check-sat` / `check-sat-assuming` 后于同帧执行 `get-value` 或 `get-unsat-assumptions`；
/// 4. 回传原生模型给 `symcc` 解码器前过滤全部二元/大整数扩展定义，仅保留合法零/一元定义。
#[derive(Debug)]
pub struct JoinedProxySolver {
    process_config: Cvc5ProcessConfig,
    session: Option<Cvc5Session>,
    buffer: Vec<u8>,
    models_requested: bool,
    next_frame_id: u64,
    active_frame: Option<SmtFrame>,
    last_result: Option<ProxyCheckResult>,
    last_raw_model: Option<String>,
}

impl JoinedProxySolver {
    pub fn new(process_config: Cvc5ProcessConfig) -> Self {
        Self {
            process_config,
            session: None,
            buffer: Vec::new(),
            models_requested: false,
            next_frame_id: 0,
            active_frame: None,
            last_result: None,
            last_raw_model: None,
        }
    }

    pub fn process_config(&self) -> &Cvc5ProcessConfig {
        &self.process_config
    }

    /// 分配带唯一前缀 `dw_q<id>_` 的新查询帧。
    pub fn begin_frame(&mut self) -> SmtFrame {
        let frame_id = self.next_frame_id;
        self.next_frame_id += 1;
        SmtFrame {
            frame_id,
            ..SmtFrame::default()
        }
    }

    /// 挂载下一轮 `check_unsat_raw` 或 `execute_armed_frame` 使用的扩展帧。
    pub fn arm_frame(&mut self, frame: SmtFrame) {
        self.active_frame = Some(frame);
    }

    /// 获取最近一次求解的同帧结果。
    pub fn last_result(&self) -> Option<&ProxyCheckResult> {
        self.last_result.as_ref()
    }

    /// 获取最近一次 SAT 求解的未过滤原始 cvc5 模型文本。
    pub fn last_raw_model(&self) -> Option<&str> {
        self.last_raw_model.as_deref()
    }

    /// 显式终止长驻 cvc5 子进程。
    pub async fn clean_up(&mut self) {
        if let Some(mut sess) = self.session.take() {
            sess.kill().await;
        }
    }

    /// 执行已挂载帧的联合求解并提取同帧见证值或假设核。
    pub async fn execute_armed_frame(&mut self) -> Result<ProxyCheckResult> {
        let prefix = String::from_utf8(std::mem::take(&mut self.buffer))
            .map_err(|e| Error::Serialization(format!("缓冲 SMT 脚本非 UTF-8: {e}")))?;
        let frame = self.active_frame.take().unwrap_or_default();
        self.execute_raw_frame(&prefix, &frame).await
    }

    /// 直接在长驻 cvc5 会话中执行 `prefix_script + frame`，同帧提取模型与见证值。
    pub async fn execute_raw_frame(
        &mut self,
        prefix_script: &str,
        frame: &SmtFrame,
    ) -> Result<ProxyCheckResult> {
        let res = self.run_combined(prefix_script, frame).await;
        if res.is_err()
            && let Some(mut sess) = self.session.take()
        {
            sess.kill().await;
        }
        res
    }

    async fn ensure_session(&mut self) -> Result<&mut Cvc5Session> {
        let need_spawn = match &mut self.session {
            Some(s) => s.child.try_wait().ok().flatten().is_some(),
            None => true,
        };
        if need_spawn {
            if let Some(mut old) = self.session.take() {
                old.kill().await;
            }
            let spawned = Cvc5Session::spawn(&self.process_config)?;
            self.session = Some(spawned);
        }
        Ok(self.session.as_mut().expect("session 已初始化"))
    }

    async fn run_combined(
        &mut self,
        prefix_script: &str,
        frame: &SmtFrame,
    ) -> Result<ProxyCheckResult> {
        let mut script = String::with_capacity(prefix_script.len() + 2048);
        script.push_str("(reset)\n");
        if self.process_config.produce_models || self.models_requested {
            script.push_str("(set-option :produce-models true)\n");
        }
        if self.process_config.produce_unsat_assumptions && !frame.assumptions.is_empty() {
            script.push_str("(set-option :produce-unsat-assumptions true)\n");
        }
        script.push_str("(set-logic ALL)\n");

        let index = if !prefix_script.is_empty() {
            let items = parse_smt_items(prefix_script)?;
            let idx = index_cedar_items(&items);
            for item in &items {
                if let Some(head) = item
                    .expr
                    .as_list()
                    .and_then(|l| l.first())
                    .and_then(|e| e.as_symbol())
                    && matches!(
                        head,
                        "reset" | "set-logic" | "set-option" | "check-sat" | "get-model"
                    )
                {
                    continue;
                }
                script.push_str(&item.expr.render());
                script.push('\n');
            }
            idx
        } else {
            CedarScriptIndex::default()
        };

        for line in &frame.extension_script {
            let resolved = resolve_anchor_placeholders(line, &index);
            script.push_str(&resolved);
            script.push('\n');
        }

        if frame.assumptions.is_empty() {
            script.push_str("(check-sat)\n");
        } else {
            script.push_str("(check-sat-assuming (");
            script.push_str(&frame.assumptions.join(" "));
            script.push_str("))\n");
        }

        let want_models = self.process_config.produce_models || self.models_requested;
        self.last_raw_model = None;
        let session = self.ensure_session().await?;
        session
            .send_all(&script)
            .await
            .map_err(cedar_policy_symcc::err::Error::from)?;

        let status_raw = session
            .read_balanced_response()
            .await
            .map_err(cedar_policy_symcc::err::Error::from)?;
        let status = status_raw.trim();

        let mut captured_raw_model: Option<String> = None;
        let result = match status {
            "unsat" => {
                let mut unsat_assumptions = Vec::new();
                if !frame.assumptions.is_empty() {
                    session
                        .send_all("(get-unsat-assumptions)\n")
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    let core_raw = session
                        .read_balanced_response()
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    if let Ok(parsed) = parse_single_sexpr(&core_raw)
                        && let Some(items) = parsed.as_list()
                    {
                        for item in items {
                            unsat_assumptions.push(item.render());
                        }
                    }
                }
                ProxyCheckResult::Unsat { unsat_assumptions }
            }
            "sat" => {
                let mut raw_model = String::new();
                let mut filtered_cedar_model = String::from("(\n)\n");
                if want_models {
                    session
                        .send_all("(get-model)\n")
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    raw_model = session
                        .read_balanced_response()
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    if raw_model.trim_start().starts_with("(error") {
                        return Err(Error::Symcc(Box::new(
                            cedar_policy_symcc::err::Error::SolverError(SolverError::Solver(
                                raw_model.trim().to_string(),
                            )),
                        )));
                    }
                    filtered_cedar_model = filter_model_for_symcc(
                        &raw_model,
                        &[DOGWOOD_EXT_PREFIX, DOGWOOD_ANCHOR_PREFIX],
                    )?;
                }

                let mut extracted_values = Vec::new();
                if !frame.value_queries.is_empty() {
                    let resolved_queries: Vec<String> = frame
                        .value_queries
                        .iter()
                        .map(|q| resolve_anchor_placeholders(q, &index))
                        .collect();
                    let cmd = format!("(get-value ({}))\n", resolved_queries.join(" "));
                    session
                        .send_all(&cmd)
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    let val_raw = session
                        .read_balanced_response()
                        .await
                        .map_err(cedar_policy_symcc::err::Error::from)?;
                    if val_raw.trim_start().starts_with("(error") {
                        return Err(Error::Symcc(Box::new(
                            cedar_policy_symcc::err::Error::SolverError(SolverError::Solver(
                                val_raw.trim().to_string(),
                            )),
                        )));
                    }
                    let pairs = parse_get_value_pairs(&val_raw)?;
                    for ((orig_key, _), (_, val_sexpr)) in
                        frame.value_queries.iter().zip(resolved_queries.iter()).zip(pairs)
                    {
                        extracted_values.push((orig_key.clone(), val_sexpr.render()));
                    }
                }
                if !raw_model.is_empty() {
                    captured_raw_model = Some(raw_model);
                }
                ProxyCheckResult::Sat {
                    filtered_cedar_model,
                    extracted_values,
                }
            }
            "unknown" => ProxyCheckResult::Unknown {
                reason: "cvc5 返回 unknown（可能触发 --tlimit-per 超时）".to_string(),
            },
            other => {
                return Err(Error::Symcc(Box::new(
                    cedar_policy_symcc::err::Error::SolverError(SolverError::Solver(
                        other.to_string(),
                    )),
                )));
            }
        };

        self.last_raw_model = captured_raw_model;
        self.last_result = Some(result.clone());
        Ok(result)
    }
}

impl Solver for JoinedProxySolver {
    fn smtlib_input(&mut self) -> &mut (dyn tokio::io::AsyncWrite + Unpin + Send) {
        &mut self.buffer
    }

    async fn enable_models(&mut self) -> std::result::Result<(), SolverError> {
        self.models_requested = true;
        Ok(())
    }

    async fn check_sat(&mut self) -> std::result::Result<Decision, SolverError> {
        let res = self
            .execute_armed_frame()
            .await
            .map_err(|e| SolverError::Solver(e.to_string()))?;
        Ok(match res {
            ProxyCheckResult::Unsat { .. } => Decision::Unsat,
            ProxyCheckResult::Sat { .. } => Decision::Sat,
            ProxyCheckResult::Unknown { .. } => Decision::Unknown,
        })
    }

    async fn check_sat_with_model(&mut self) -> std::result::Result<DecisionWithModel, SolverError> {
        self.models_requested = true;
        let res = self
            .execute_armed_frame()
            .await
            .map_err(|e| SolverError::Solver(e.to_string()))?;
        Ok(match res {
            ProxyCheckResult::Unsat { .. } => DecisionWithModel::Unsat,
            ProxyCheckResult::Sat {
                filtered_cedar_model,
                ..
            } => DecisionWithModel::Sat {
                model: filtered_cedar_model,
            },
            ProxyCheckResult::Unknown { .. } => DecisionWithModel::Unknown,
        })
    }
}

fn resolve_anchor_placeholders(line: &str, index: &CedarScriptIndex) -> String {
    if !line.contains("{{anchor:") {
        return line.to_string();
    }
    let mut out = line.to_string();
    for (var_id, (smt_name, _)) in &index.vars {
        let token = format!("{{{{anchor:{var_id}}}}}");
        if out.contains(&token) {
            out = out.replace(&token, smt_name);
        }
    }
    out
}

fn find_in_path_var(binary: &str, path_var: Option<&OsStr>) -> Option<PathBuf> {
    let path_var = path_var?;
    for dir in std::env::split_paths(path_var) {
        let candidate = dir.join(binary);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// 纯函数路径解析器（优先级：`configured` -> `CVC5` -> `PATH` -> `/opt/homebrew/bin/cvc5`）。
pub fn resolve_cvc5_path_with(
    configured: Option<&Path>,
    env_cvc5: Option<&OsStr>,
    env_path: Option<&OsStr>,
    fallback: &Path,
) -> Result<PathBuf> {
    if let Some(path) = configured {
        if path.is_file() {
            return Ok(path.to_path_buf());
        }
        return Err(Error::SolverNotFound(format!(
            "配置的 cvc5_path 不存在: {}",
            path.display()
        )));
    }

    if let Some(env_val) = env_cvc5.filter(|v| !v.is_empty()) {
        let env_path_buf = PathBuf::from(env_val);
        if env_path_buf.is_file() {
            return Ok(env_path_buf);
        }
        if env_path_buf.components().count() == 1
            && let Some(found) = find_in_path_var(&env_path_buf.to_string_lossy(), env_path)
        {
            return Ok(found);
        }
        return Err(Error::SolverNotFound(format!(
            "环境变量 CVC5 指向不存在的可执行文件: {}",
            env_path_buf.display()
        )));
    }

    if let Some(found) = find_in_path_var("cvc5", env_path) {
        return Ok(found);
    }

    if fallback.is_file() {
        return Ok(fallback.to_path_buf());
    }

    Err(Error::SolverNotFound(format!(
        "已检查 config.cvc5_path、CVC5 环境变量、PATH 与 {}",
        fallback.display()
    )))
}

/// 按标准优先级解析 `cvc5` 可执行文件路径。
pub fn resolve_cvc5_path(configured: Option<&Path>) -> Result<PathBuf> {
    let env_cvc5 = std::env::var_os("CVC5");
    let env_path = std::env::var_os("PATH");
    resolve_cvc5_path_with(
        configured,
        env_cvc5.as_deref(),
        env_path.as_deref(),
        Path::new(HOMEBREW_CVC5_FALLBACK),
    )
}
