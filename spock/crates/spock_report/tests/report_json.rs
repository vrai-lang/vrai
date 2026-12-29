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
    assert_eq!(coverage.spec_fields, ["x", "p.a", "p.b"]);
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
    let zero = resolve_state_fields(&program, &["zero".into()]).unwrap();
    assert_eq!(zero, ["zero"]);
    assert_eq!(
        unobserved_fields_per_line(&program, &trace, &zero),
        [LineUnobserved { line: 2, fields: zero }]
    );
    let error = resolve_state_fields(&program, &["p.c".into(), "oops".into()]).unwrap_err();
    assert_eq!(error, "unknown State field `p.c` (available: x, p.a, p.b, zero)");
}

#[test]
fn named_derived_fields_do_not_expand_stored_prefixes() {
    let source = "struct Pair { a: Int, b: Int, sum: Int = self.a + self.b }
        struct State { p: Pair, total: Int = self.p.sum, mirror: Pair = self.p }
        impl State {
            action init() -> State { State { p: Pair { a: 1, b: 2 } } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; deadlock = false; }";
    let program = spock_types::load("pair.spock", source, Some("m")).unwrap();
    let resolve = |name: &str| resolve_state_fields(&program, &[name.into()]).unwrap();
    assert_eq!(resolve("p"), ["p.a", "p.b"]);
    assert_eq!(resolve("p.sum"), ["p.sum"]);
    assert_eq!(resolve("total"), ["total"]);
    assert_eq!(resolve("mirror"), ["mirror.a", "mirror.b"]);

    let log = r#"{"state":{"p":{"sum":3},"total":3,"mirror":{"a":1}}}
{"state":{"p":{"a":1,"b":2},"mirror":{"b":2}}}"#;
    let trace = spock_types::trace(&program, "pair.jsonl", log).unwrap();
    let required = resolve_state_fields(
        &program,
        &["mirror".into(), "p.sum".into(), "total".into(), "mirror.a".into()],
    )
    .unwrap();
    assert_eq!(
        unobserved_fields_per_line(&program, &trace, &required),
        [
            LineUnobserved { line: 1, fields: vec!["mirror.b".into()] },
            LineUnobserved {
                line: 2,
                fields: vec!["p.sum".into(), "total".into(), "mirror.a".into()]
            },
        ]
    );
}

#[test]
fn a_sequence_with_derived_observations_is_still_one_stored_leaf() {
    let source = "struct Entry { x: Int, zero: Bool = self.x == 0 }
        struct State { entries: Seq<Entry> }
        impl State {
            action init() -> State { State { entries: [] } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }";
    let program = spock_types::load("entries.spock", source, Some("m")).unwrap();
    assert_eq!(resolve_state_fields(&program, &["entries".into()]).unwrap(), ["entries"]);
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
