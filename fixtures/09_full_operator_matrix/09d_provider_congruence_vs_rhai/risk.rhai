// Readable mirror of the inline script in providers.json (the CLI loads the
// inline form via ProviderDeclarations::from_json). The real output set of
// Risk::Score is exactly {0.10, 0.90} for string payloads.

fn evaluate(payload) {
    if type_of(payload) == "()" { return #{ score: parse_decimal("-1.0") }; }
    let score = if payload.contains("SECRET") { parse_decimal("0.90") } else { parse_decimal("0.10") };
    #{ score: score }
}

fn at(o, target) {
    if type_of(target) == "()" { return false; }
    o.score == target
}