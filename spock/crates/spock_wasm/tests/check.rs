//! `check`, natively: the report `spock check --json` prints, and what `spock check` prints,
//! by the same code.

mod common;

use common::timeless;
use serde_json::Value;
use spock_wasm::{CheckOptions, LintWasmOptions, check_report, lint_report, options_of};

#[test]
fn lint_checks_sibling_guards_using_only_supplied_files() {
    let models = include_str!("../../spock/tests/fixtures/lint_models.spock")
        .replace("MAX = 5", "MAX = limits::BIG");
    let source = format!("use limits;\n{models}");
    let mut options = LintWasmOptions { model: Some("small".into()), ..Default::default() };
    let lint = |options: &LintWasmOptions| {
        serde_json::from_str::<Value>(&lint_report(&source, options)).unwrap()
    };
    let missing = lint(&options);
    assert_eq!(missing["ok"], false, "{missing}");
    assert!(missing["lints"].as_array().unwrap().is_empty());
    assert!(missing["text"].as_str().unwrap().contains("limits.spock"), "{missing}");

    fn guard(report: &Value) -> Option<&Value> {
        assert_eq!(report["ok"], true, "{report}");
        report["lints"].as_array().unwrap().iter().find(|lint| {
            lint["code"] == "redundant-guard"
                && lint["message"].as_str().unwrap().contains("self.n < 3")
        })
    }
    options.files.insert("limits.spock".into(), "const BIG: Int = 1;".into());
    let redundant = lint(&options);
    let finding = guard(&redundant).unwrap_or_else(|| panic!("{redundant}"));
    assert!(finding["measured"]["models"]["big"].is_object(), "{finding}");

    options.files.insert("limits.spock".into(), "const BIG: Int = 5;".into());
    let needed = lint(&options);
    assert!(guard(&needed).is_none(), "{needed}");
}

#[test]
fn lint_locates_guard_text_in_a_supplied_module() {
    let source = "use counter;
        model m { init = counter::State::init; next = counter::State::next; deadlock = false; }";
    let counter = "struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action inc(self) -> State {
                require self.n < 2;
                require self.n < 3;
                Self { n: self.n + 1 }
            }
            action next(self) -> State { self.inc() }
        }";
    let options = LintWasmOptions {
        files: [("counter.spock".into(), counter.into())].into(),
        ..Default::default()
    };
    let report: Value = serde_json::from_str(&lint_report(source, &options)).unwrap();
    assert_eq!(report["ok"], true, "{report}");
    let guard = report["lints"]
        .as_array()
        .unwrap()
        .iter()
        .find(|lint| lint["code"] == "redundant-guard")
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(guard["location"]["file"], "counter.spock");
    assert_eq!(guard["location"]["line"], 6);
    assert!(guard["message"].as_str().unwrap().contains("self.n < 3"), "{guard}");
}

fn spec(file: &str) -> String {
    let path = format!("{}/../../specs/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn check(source: &str, options: &str) -> Value {
    let options: CheckOptions = options_of(options).expect("the options");
    serde_json::from_str(&check_report(source, &options)).expect("a report is JSON")
}

const VIEW_MODELS: &str = "struct State { n: Int }
    impl State {
        action init() -> State { State { n: 0 } }
        action step(self) -> State {
            if self.n < 2 { State { n: self.n + 1 } } else { self }
        }
        action toggle(self) -> State { State { n: 1 - self.n } }
        fn small(self) -> Bool { self.n < 2 }
        fn identity(self) -> Int { self.n }
        fn constant(self) -> Int { 0 }
    }
    model plain { init = State::init; next = State::step; invariants = [State::small]; }
    model safe_toggle { ..plain; next = State::toggle; }
    model injective { ..plain; view = State::identity; }
    model merged { ..plain; view = State::constant; }";

fn model_report(source: &str, model: &str, text: bool) -> Value {
    let options = CheckOptions { model: Some(model.into()), text, ..Default::default() };
    let report: Value = serde_json::from_str(&check_report(source, &options)).unwrap();
    assert_eq!(report.get("text").is_some(), text, "{report}");
    report
}

#[test]
fn plain_refutes_small_at_two() {
    for text in [false, true] {
        let report = model_report(VIEW_MODELS, "plain", text);
        assert_eq!(report["outcome"]["kind"], "invariant", "{report}");
        assert_eq!(report["outcome"]["name"], "State::small");
        assert_eq!(report["trace"][2]["state"]["n"], 2, "{report}");
        if text {
            let printed = report["text"].as_str().unwrap();
            assert!(printed.contains("invariant State::small is violated"), "{printed}");
            assert!(printed.contains("n = 2"), "{printed}");
        }
    }
}

#[test]
fn safe_toggle_passes() {
    for text in [false, true] {
        let report = model_report(VIEW_MODELS, "safe_toggle", text);
        assert_eq!(report["outcome"]["kind"], "ok", "{report}");
        assert_eq!(report["distinct"], 2);
        if text {
            assert!(report["text"].as_str().unwrap().starts_with("safe_toggle: ok,"), "{report}");
        }
    }
}

fn assert_view_refused(model: &str, text: bool) {
    let report = model_report(VIEW_MODELS, model, text);
    let message = "spock check doesn't check views on the full state graph";
    assert_eq!(report["outcome"]["kind"], "error", "{report}");
    assert_eq!(report["outcome"]["message"], message, "{report}");
    if text {
        assert_eq!(report["text"], format!("error: {message}\n"));
    }
}

#[test]
fn a_constant_view_cannot_hide_the_violation_in_json() {
    assert_view_refused("merged", false);
}

#[test]
fn a_constant_view_cannot_hide_the_violation_in_text() {
    assert_view_refused("merged", true);
}

#[test]
fn even_an_injective_view_is_refused_in_json() {
    assert_view_refused("injective", false);
}

#[test]
fn even_an_injective_view_is_refused_in_text() {
    assert_view_refused("injective", true);
}

#[test]
fn covers_take_priority_over_the_view() {
    let source = concat!(
        include_str!("../../spock_engine/tests/fixtures/history_fork.spock"),
        "\nimpl State { fn key(self) -> Int { 0 } }
     model viewed { ..m; view = State::key; }"
    );
    for text in [false, true] {
        let report = model_report(source, "viewed", text);
        assert_eq!(report["outcome"]["kind"], "error", "{report}");
        let message = report["outcome"]["message"].as_str().unwrap();
        println!("{message}");
        // Without experimental-ghost-carriers the loader rejects the fixture first.
        assert!(
            matches!(
                message,
                "unsupported ghost fields" | "this command does not check covers goals"
            ),
            "{report}"
        );
        if text {
            assert!(report["text"].as_str().unwrap().contains(message), "{report}");
        }
    }
}

#[test]
fn pure_past_keeps_its_specific_view_error() {
    let source = include_str!("../../spock/tests/fixtures/unchecked_refusals.spock");
    let message = "cannot check pure-past safety: symmetry and views can merge";
    for text in [false, true] {
        let report = model_report(source, "past_live_view", text);
        assert_eq!(report["outcome"]["kind"], "error", "{report}");
        assert!(report["outcome"]["message"].as_str().unwrap().contains(message), "{report}");
        if text {
            assert!(report["text"].as_str().unwrap().contains(message), "{report}");
        }
    }
}

#[test]
fn a_violation_is_reported_with_its_trace() {
    let report = check(&spec("die_hard.spock"), r#"{"path": "specs/die_hard.spock"}"#);
    assert_eq!(report["spec"], "specs/die_hard.spock");
    assert_eq!(report["outcome"]["kind"], "invariant");
    assert_eq!(report["outcome"]["name"], "State::not_solved");
    assert_eq!(report["trace"].as_array().map(Vec::len), Some(7));
    assert_eq!(report.get("text"), None, "text only when asked");
}

#[test]
fn the_text_is_what_spock_check_prints() {
    let options = r#"{"path": "specs/die_hard.spock", "text": true}"#;
    let report = check(&spec("die_hard.spock"), options);
    let text = timeless(report["text"].as_str().expect("the text"));
    let error = "error: invariant State::not_solved is violated\n  --> specs/die_hard.spock:";
    assert!(text.starts_with(error), "{text}");
    let behavior = "a shortest behavior to a state that violates it, 7 states:\n  \
                    1  State::init\n       big = 0\n       small = 0\n  2  State::next\n";
    assert!(text.contains(behavior), "{text}");
    let summary = "die_hard: 14 distinct states, depth 7 (73 generated in T s)\n\
                   🖖 \"Highly illogical.\" — Spock\n";
    assert!(text.ends_with(summary), "{text}");
}

#[test]
fn a_model_that_holds_prints_one_line() {
    let report = check(&spec("tcommit.spock"), r#"{"model": "three_rms", "text": true}"#);
    let text = timeless(report["text"].as_str().expect("the text"));
    assert_eq!(text, "three_rms: ok, 34 distinct states, depth 7 (94 generated in T s) 🖖\n");
}

#[test]
fn a_model_that_holds_has_tlcs_counts() {
    let report = check(&spec("tcommit.spock"), r#"{"model": "three_rms"}"#);
    assert_eq!(report["outcome"]["kind"], "ok");
    assert_eq!((report["distinct"].as_u64(), report["depth"].as_u64()), (Some(34), Some(7)));
    assert_eq!(report["spec"], "spec.spock");
}

#[test]
fn a_spec_error_is_located_in_the_spec() {
    let report = check("type Pid = 0..=1;\nmodel m { init = nope; }\n", "{}");
    assert_eq!(report["outcome"]["kind"], "error");
    assert_eq!(report["outcome"]["location"]["file"], "spec.spock");
    assert_eq!(report["outcome"]["location"]["line"], 2);
}

#[test]
fn a_spec_errors_text_shows_where_it_is() {
    let report = check("type Pid = 0..=1;\nmodel m { init = nope; }\n", r#"{"text": true}"#);
    let text = "error: there's no function nope\n --> spec.spock:2:18\n  |\n\
                2 | model m { init = nope; }\n  |                  ^^^^\n";
    assert_eq!(report["text"], text);
}

#[test]
fn the_cap_on_distinct_states_stops_the_check() {
    let report = check(&spec("tcommit.spock"), r#"{"model": "three_rms", "maxDistinct": 5}"#);
    assert_eq!(report["outcome"]["kind"], "error");
    let message = report["outcome"]["message"].as_str().expect("a message");
    assert!(message.starts_with("stopped after"), "{message}");
}

#[test]
fn unknown_options_are_refused() {
    let err = options_of::<CheckOptions>(r#"{"modle": "m"}"#).expect_err("a typo");
    assert!(err.contains("unknown field `modle`"), "{err}");
}

#[test]
fn files_option_resolves_used_modules_and_locates_errors() {
    let main_spec = r#"
use helper::Helper;

struct State {
    n: Int,
}

impl State {
    action init() -> State {
        State { n: Helper::start() }
    }

    action next(self) -> State {
        require self.n < 2;
        State { n: self.n + 1 }
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let helper_ok = r#"
struct Helper {}
impl Helper {
    fn start() -> Int { 0 }
}
"#;
    let opts = serde_json::json!({
        "path": "main.spock",
        "files": { "helper.spock": helper_ok },
    });
    let report = check(main_spec, &opts.to_string());
    assert_eq!(report["outcome"]["kind"], "ok", "{report}");
    assert_eq!(report["distinct"], 3);

    let validated: Value = serde_json::from_str(&spock_wasm::validate_report(
        main_spec,
        &options_of(&opts.to_string()).unwrap(),
    ))
    .unwrap();
    assert_eq!(validated["ok"], true, "{validated}");
    let linted: Value = serde_json::from_str(&spock_wasm::lint_report(
        main_spec,
        &options_of(&opts.to_string()).unwrap(),
    ))
    .unwrap();
    assert_eq!(linted["ok"], true, "{linted}");

    // Without `files`, the missing-files error preserves the historical NO_FILES message.
    let no_files = check(main_spec, r#"{"path": "main.spock"}"#);
    assert_eq!(no_files["outcome"]["kind"], "error");
    assert!(
        no_files["outcome"]["message"]
            .as_str()
            .unwrap()
            .contains("the wasm build checks only the file it is given"),
        "{no_files}"
    );

    // An error inside the used module locates the exact file and line.
    let helper_bad = "struct Helper {}
impl Helper {
    fn start() -> Int { nope }
}
";
    let bad_opts = serde_json::json!({
        "path": "main.spock",
        "text": true,
        "files": { "helper.spock": helper_bad },
    });
    let bad = check(main_spec, &bad_opts.to_string());
    assert_eq!(bad["outcome"]["kind"], "error", "{bad}");
    assert_eq!(bad["outcome"]["location"]["file"], "helper.spock");
    assert_eq!(bad["outcome"]["location"]["line"], 3);
    assert!(bad["text"].as_str().unwrap().contains("helper.spock:3:"), "{bad}");
}

#[test]
fn memory_budget_stops_exploration() {
    let report = check(&spec("tcommit.spock"), r#"{"model":"three_rms","maxMemoryBytes":1}"#);
    assert_eq!(report["outcome"]["kind"], "error", "{report}");
    assert!(
        report["outcome"]["message"].as_str().unwrap().contains("Out of available memory"),
        "{report}"
    );
}
