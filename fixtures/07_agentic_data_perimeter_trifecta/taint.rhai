// `Taint::Score(payload) -> { score: decimal }`, plus a method
// `above(threshold: decimal) -> bool`. Scores exfil payload sensitivity.
fn evaluate(payload) {
    // Defensive per the provider contract: any argument may be absent (unit).
    if type_of(payload) == "()" {
        return #{ score: parse_decimal("-1.0") };
    }

    let score = if payload.contains("SECRET") {
        parse_decimal("0.90")
    } else if payload.contains("INTERNAL") {
        parse_decimal("0.60")
    } else {
        parse_decimal("0.10")
    };
    #{ score: score }
}

// The method takes the base record first, then its declared decimal argument.
fn above(o, threshold) {
    if type_of(threshold) == "()" {
        return false;
    }

    o.score > threshold
}