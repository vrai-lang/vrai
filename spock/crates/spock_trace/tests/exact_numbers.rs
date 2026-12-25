//! A number in a JSON trace is read as written. Read through `f64`, as it once was, a value the
//! model never reaches could round onto one it does, and the trace passed.

use spock_trace::check_str;

const SPEC: &str = r#"
struct State { q: Rational, f: f16, n: Int }
impl State {
    action init() -> State { State { q: Rational::new(1, 1), f: 1.0, n: 0 } }
    action step(self) -> State { self }
}
model exact { init = State::init; next = State::step; }
"#;

fn check(line: &str) -> Result<(), spock_trace::Rejected> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("exact.spock");
    std::fs::write(&spec, SPEC).expect("the spec is written");
    check_str(&spec, Some("exact"), line).map(|_| ())
}

/// The line says something other than the model's state: a divergence, not a match and not a
/// line that could not be read.
fn diverges(line: &str) {
    let rejected = check(line).expect_err(line);
    let message = rejected.to_string();
    assert!(message.contains("no behavior of exact matches line 1"), "{line}: {message}");
}

#[test]
fn a_rational_is_not_rounded_onto_the_models() {
    check(r#"{"state":{"q":1,"f":1.0,"n":0}}"#).expect("the model's own state");
    diverges(r#"{"state":{"q":1.000000000000000001}}"#);
}

#[test]
fn a_float_is_rounded_once_to_its_own_width() {
    // Just above the midpoint of 1.0 and the next `f16`: nearest is the next one. Through
    // `f64` it lands on the midpoint and ties to 1.0.
    diverges(r#"{"state":{"f":1.0004882812500000001}}"#);
}

#[test]
fn the_same_holds_of_a_refused_line_in_a_strict_trace() {
    let program = spock_types::load("exact.spock", SPEC, Some("exact")).expect("it loads");
    let text =
        "{\"state\":{\"n\":-0}}\n{\"refused\":true,\"action\":\"State::step\",\"args\":[]}\n";
    let (trace, probes) = spock_types::strict_trace(&program, "strict.jsonl", text).expect("reads");
    assert_eq!((trace.events.len(), probes.len()), (1, 1));
}
