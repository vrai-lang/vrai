//! An ordinary model check promises the full graph. Merging 1 with 0 hides the step to 2.
#![cfg(feature = "check")]

use spock_trace::{Rejected, check_model};

const MODELS: &str = "struct State { n: Int }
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

fn check(source: &str, model: &str) -> Result<spock_engine::Report, Rejected> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("model.spock");
    std::fs::write(&path, source).unwrap();
    check_model(path, Some(model))
}

#[test]
fn plain_refutes_small_at_two() {
    let error = check(MODELS, "plain").unwrap_err().to_string();
    assert!(error.contains("invariant State::small is violated"), "{error}");
    assert!(error.contains("n = 2"), "{error}");
}

#[test]
fn safe_toggle_passes() {
    let report = check(MODELS, "safe_toggle").unwrap();
    assert!(matches!(report.outcome, spock_engine::Outcome::Ok));
    assert_eq!(report.distinct, 2);
}

fn assert_view_refused(model: &str) {
    let error = check(MODELS, model).unwrap_err();
    assert_eq!(error.to_string(), "spock check doesn't check views on the full state graph");
}

#[test]
fn a_constant_view_cannot_hide_the_violation() {
    assert_view_refused("merged");
}

#[test]
fn even_an_injective_view_is_refused() {
    assert_view_refused("injective");
}

#[test]
fn covers_take_priority_over_the_view() {
    let source = concat!(
        include_str!("../../spock_engine/tests/fixtures/history_fork.spock"),
        "\nimpl State { fn key(self) -> Int { 0 } }
     model viewed { ..m; view = State::key; }"
    );
    let error = check(source, "viewed").unwrap_err().to_string();
    println!("{error}");
    // Without experimental-ghost-carriers the loader rejects the fixture first.
    assert!(
        error.contains("unsupported ghost fields")
            || error == "this command does not check covers goals",
        "{error}"
    );
}

#[test]
fn pure_past_keeps_its_specific_view_error() {
    let source = include_str!("../../spock/tests/fixtures/unchecked_refusals.spock");
    let error = check(source, "past_live_view").unwrap_err().to_string();
    assert!(
        error.contains("cannot check pure-past safety: symmetry and views can merge"),
        "{error}"
    );
}
