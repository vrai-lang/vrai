//! F0030. Exercise the ordinary command, including its exact finite JSON prefix.
use serde_json::Value;
use std::{path::Path, process::Command};

const FLAG: &str = "--experimental-fair-past";
const HISTORY: &str = r#"// past.fair
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action normal(self) -> State { State { n: if self.n == 0 { 1 } else { 2 } } }
    action skip(self) -> State { State { n: 2 } }
    fn ready(self) -> Bool { self.n == 1 }
    fn done(self) -> Bool { self.n == 2 }
    fn ordered() -> Temporal { always(State::done ==> once(State::ready)) }
}
model history_ok {
    init = State::init;
    next = State::normal;
    fairness = [weakly_fair(State::normal)];
    properties = [State::ordered];
}
model history_bad {
    ..history_ok;
    next = State::skip;
    fairness = [weakly_fair(State::skip)];
}
"#;

fn run(path: &Path, model: &str, flags: &[&str], code: i32) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .arg("check")
        .arg(path)
        .args([
            "--model",
            model,
            "--local",
            "--no-config",
            "--workers",
            "1",
            "--json",
            "--no-cache",
        ])
        .args(flags)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(code), "{model} {flags:?}: {out:?}");
    let value: Value = serde_json::from_slice(&out.stdout).unwrap();
    if code == 0 || code == 1 {
        assert_eq!(value["unchecked"].as_array().unwrap().len(), 0, "{value}");
        assert_eq!(value["outcome"]["kind"], if code == 0 { "ok" } else { "property" });
    } else {
        assert_ne!(value["outcome"]["kind"], "ok");
        assert_ne!(value["outcome"]["kind"], "property");
    }
    value
}

fn prefix(report: &Value, name: &str, expected: &[i64]) {
    assert_eq!(report["outcome"]["name"], name);
    assert!(report["back_to"].is_null() && report["back_step"].is_null());
    let trace = report["trace"].as_array().unwrap();
    assert!(trace[0]["action"].is_null());
    let states: Vec<_> = trace.iter().map(|s| s["state"]["n"].as_i64().unwrap()).collect();
    assert_eq!(states, expected);
}

fn check(source: &str, code: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("example.spock");
    std::fs::write(&path, source).unwrap();
    run(&path, "example", &[FLAG], code)
}

#[test]
fn history_requires_an_opt_in_and_ends_at_the_first_failure() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("history.spock");
    std::fs::write(&file, HISTORY).unwrap();
    let path = file.as_path();
    for model in ["history_ok", "history_bad"] {
        run(path, model, &[], 150);
    }
    run(path, "history_ok", &[FLAG], 0);
    prefix(&run(path, "history_bad", &[FLAG], 1), "State::ordered", &[0, 2]);
    run(path, "history_ok", &[FLAG, "--max-distinct", "1"], 150);
}

const MODEL: &str = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        if self.n == 0 { any { State { n: 3 }, State { n: 1 } } }
        else if self.n == 1 { State { n: 2 } } else { self }
    }
    action advance(self) -> State { State { n: 2 } }
    fn bad(self) -> Bool { self.n == 3 }
    fn zero(self) -> Bool { self.n == 0 }
    fn nonzero(self) -> Bool { self.n != 0 }
    fn ordered() -> Temporal { always(!once(State::bad)) }
}
model example {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::advance)];
    properties = [State::ordered];
}
"#;

#[test]
fn a_trapped_failure_blocks_success_but_does_not_mask_a_later_fair_failure() {
    let refused = check(MODEL, 150);
    assert_eq!(refused["outcome"]["cause"], "fairness", "{refused}");
    assert!(refused["trace"].as_array().unwrap().is_empty());
    let both = MODEL.replace("self.n == 3", "self.n == 3 || self.n == 2");
    prefix(&check(&both, 1), "State::ordered", &[0, 1, 2]);
}

#[test]
fn no_starts_no_extension_and_an_error_beyond_the_cut_refuse() {
    let empty = check(&MODEL.replace("State { n: 0 }", "require false; State { n: 0 }"), 150);
    assert_eq!(empty["outcome"]["cause"], "empty_init");
    let trapped = check(
        &MODEL.replace(
            "advance(self) -> State { State { n: 2 }",
            "advance(self) -> State { State { n: 9 }",
        ),
        150,
    );
    assert_eq!(trapped["outcome"]["cause"], "fairness");
    let fault = MODEL.replace("self.n == 3", "self.n == 0").replace(
        "advance(self) -> State { State { n: 2 }",
        "advance(self) -> State { State { n: 2 / (1 - self.n) }",
    );
    let refused = check(&fault, 150);
    assert!(refused.to_string().contains("division"), "{refused}");
}

#[test]
fn equal_endpoints_retain_both_histories_in_either_order() {
    let diamond = MODEL
        .replace("n: 3 }, State { n: 1", "n: 2 }, State { n: 1")
        .replace("self.n == 1 { State { n: 2", "self.n < 3 { State { n: 3")
        .replace("State::advance", "State::next")
        .replace("self.n != 0", "self.n == 1")
        .replace("!once(State::bad)", "State::bad ==> once(State::nonzero)");
    let reversed = diamond.replace("n: 2 }, State { n: 1", "n: 1 }, State { n: 2");
    for source in [diamond, reversed] {
        prefix(&check(&source, 1), "State::ordered", &[0, 2, 3]);
    }
}

#[test]
fn a_stutter_counts_as_a_sample_but_is_not_a_change() {
    let parked = MODEL
        .replace("next = State::next", "next = State::park")
        .replace(
            "action advance(self) -> State { State { n: 2 } }",
            "action park(self) -> State { self }",
        )
        .replace("State::advance", "State::park");
    let query = |formula| parked.replace("!once(State::bad)", formula);
    prefix(&check(&query("previously(State::zero)"), 1), "State::ordered", &[0]);
    for formula in ["!previously(State::zero)", "weak_previously(State::nonzero)"] {
        let report = check(&query(formula), 1);
        prefix(&report, "State::ordered", &[0, 0]);
        assert!(report["trace"][1]["action"].is_null());
    }
    check(&query("!prev_distinct(State::zero)"), 0);
    check(
        &parked.replace(
            "weakly_fair(State::park)",
            "strongly_fair(State::park), weakly_fair(State::park)",
        ),
        0,
    );
    check(&parked.replace("weakly_fair(State::park)", ""), 150);
    check(
        &parked.replace(
            "properties = [State::ordered]",
            "properties = [State::ordered, State::ordered]",
        ),
        150,
    );
}

#[test]
fn imported_constant_and_both_strengths_bind_the_same_failure() {
    const BOUND: &str = r#"use limit::{goal};

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action advance(self) -> State { State { n: 2 } }
    action move_to(self, target: Int) -> State { State { n: target } }
    fn done(self) -> Bool { self.n == goal }
    fn early(self) -> Bool { self.n == 1 }
    fn ordered() -> Temporal { always(State::done ==> once(State::early)) }
}
model bound {
    init = State::init;
    next = State::advance;
    fairness = [
        weakly_fair(State::advance),
        all target in {2} { strongly_fair(fn(s: State) { s.move_to(target) }) }
    ];
    properties = [State::ordered];
}
"#;
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("bound.spock");
    std::fs::write(&file, BOUND).unwrap();
    std::fs::write(dir.path().join("limit.spock"), "const goal: Int = 2;\n").unwrap();
    prefix(&run(&file, "bound", &[FLAG], 1), "State::ordered", &[0, 2]);
}
