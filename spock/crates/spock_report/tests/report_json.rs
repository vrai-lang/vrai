use serde_json::Value as Json;
use spock_ir::{Program, Value};
use spock_report::json::{
    Assessment, LineUnobserved, ObservedFields, TraceCoverage, resolve_state_fields, skipped,
    trace_input_json, unobserved_fields_per_line,
};

#[test]
fn skipped_models_have_no_search_results_or_invented_grade() {
    let render = |assessment| -> Json {
        serde_json::from_str(&skipped("example.spock", Some("logs"), assessment)).unwrap()
    };
    let raw = render(None);
    assert_eq!(raw["version"], 1);
    assert_eq!(raw["model"], "logs");
    assert_eq!(raw["spec"], "example.spock");
    assert_eq!(raw["outcome"]["kind"], "skipped");
    assert_eq!(raw["outcome"]["reason"], "check = false");
    assert_eq!(raw.as_object().unwrap().len(), 4);

    let grade = Assessment {
        expected: Some("ok".into()),
        expectation_matched: false,
        passed: false,
        nonvacuity_checked: None,
        proof: None,
    };
    let assessed = render(Some(&grade));
    assert_eq!(assessed["outcome"], raw["outcome"]);
    assert_eq!(assessed["expected"], "ok");
    assert_eq!(assessed["expectation_matched"], false);
    assert_eq!(assessed["passed"], false);
    assert_eq!(assessed.as_object().unwrap().len(), 7);
}

#[test]
fn replay_inputs_keep_exact_arguments_without_predicting_state() {
    let program = Program::default();
    let empty = trace_input_json(&program, "tick", &[]);
    assert_eq!(empty["args"].as_array().unwrap().len(), 0);
    assert!(empty.get("state").is_none());

    let bits = Value::BitVec("18446744073709551615u64".parse().unwrap());
    let input = trace_input_json(&program, "State::set", &[bits, Value::Bool(false)]);
    assert_eq!(input["action"], "State::set");
    assert_eq!(input["args"][0]["type"], "u64");
    assert_eq!(input["args"][0]["value"], "18446744073709551615");
    assert_eq!(input["args"][1], false);
    assert!(input.get("state").is_none());
}

#[test]
fn per_line_gaps_survive_complete_aggregate_coverage() {
    let source = "struct Pair { a: Int, b: Int }
        struct State { x: Int, p: Pair, zero: Bool = self.x == 0 }
        impl State {
            action init() -> State { State { x: 0, p: Pair { a: 1, b: 2 } } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; deadlock = false; }";
    let program = spock_types::load("pair.spock", source, Some("m")).unwrap();
    let log = r#"{"state":{"x":0,"p":{"a":1},"zero":true}}
{"state":{"p":{"b":2}}}"#;
    let trace = spock_types::trace(&program, "pair.jsonl", log).unwrap();
    let mut session = spock_engine::trace::Session::open(&program, &Default::default()).unwrap();
    let report = session.validate(&trace);
    let coverage = TraceCoverage::of_matched(&program, &trace, report.outcome.behavior());
    assert!(coverage.missing_fields.is_empty());
    let mut stream = ObservedFields::new(&program);
    for event in &trace.events {
        stream.record(event);
    }
    let paths: Vec<_> = stream.into_paths().into_iter().collect();
    assert_eq!(paths, ["p.a", "p.b", "x", "zero"]);
    assert_eq!(paths, coverage.observed_fields);

    let required =
        resolve_state_fields(&program, &["p.b".into(), " p ".into(), "x".into()]).unwrap();
    assert_eq!(required, ["x", "p.a", "p.b"]);
    assert_eq!(
        unobserved_fields_per_line(&program, &trace, &required),
        [
            LineUnobserved { line: 1, fields: vec!["p.b".into()] },
            LineUnobserved { line: 2, fields: vec!["x".into(), "p.a".into()] },
        ]
    );
    assert!(unobserved_fields_per_line(&program, &trace, &[]).is_empty());
    let error = resolve_state_fields(&program, &["p.c".into(), "oops".into()]).unwrap_err();
    assert_eq!(error, "unknown State field `p.c` (available: x, p.a, p.b)");
}

#[test]
fn mapped_log_has_no_missing_fields_on_a_synthetic_line_zero() {
    let source = "struct State { x: Int }
        type Line = | Published { n: Int } | Reset
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { self }
            action from_log(self, line: Line) -> State {
                match line {
                    Published { n } => State { x: n },
                    Reset => State { x: 0 },
                }
            }
        }
        model m { init = State::init; next = State::next; log = State::from_log; }";
    let program = spock_types::load("log.spock", source, Some("m")).unwrap();
    let log = r#"{"line":{"Published":{"n":1}}}"#;
    let trace = spock_types::trace(&program, "log.jsonl", log).unwrap();
    assert!(trace.unnamed_start);
    assert_eq!(
        unobserved_fields_per_line(&program, &trace, &["x".into()]),
        [LineUnobserved { line: 1, fields: vec!["x".into()] }]
    );
}
