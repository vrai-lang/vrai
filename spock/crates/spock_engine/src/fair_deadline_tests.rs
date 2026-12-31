use crate::fair_deadline::{Decision, check};
use crate::{ErrorKind, Options, Outcome, Value};

// 0 -> 1 -> 2, followed by idle. The duty enables exactly the changing steps.
const MODEL: &str = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: if self.n == 0 { 1 } else { 2 } } }
    action outside(self) -> State { require self.n == 1; State { n: 9 } }
    action move_to(self, target: Int) -> State { State { n: target } }
    fn start(self) -> Bool { self.n == 0 }
    fn done(self) -> Bool { self.n == 2 }
    fn quick() -> Temporal { within(1) { leads_to(State::start, State::done) } }
}
model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::quick];
}
"#;

fn run(source: &str) -> Decision {
    let program = spock_types::load("test.spock", source, Some("m")).unwrap();
    check(&program, &Options { workers: 1, ..Options::exact() })
}

fn miss(source: &str, expected: &[i64], t: usize, far: usize) {
    let result = run(source);
    let Decision::Miss { history, t: at, far: distance } = result else { panic!("{result:?}") };
    assert_eq!((at, distance), (t, far));
    assert_eq!(history.len(), expected.len());
    assert_eq!(history[0].action, None);
    for (s, &n) in history.iter().zip(expected) {
        assert_eq!(s.fields, [Value::Int(n)]);
    }
}

#[test]
fn k_is_inclusive_but_the_next_change_is_late() {
    let program = spock_types::load("test.spock", MODEL, Some("m")).unwrap();
    let exact = Options { workers: 1, ..Options::exact() };
    assert_eq!(crate::check(&program, &exact).outcome.exit_code(), 150);
    assert_eq!(run(&MODEL.replace("within(1)", "within(2)")), Decision::Holds);
    miss(MODEL, &[0, 1, 2], 0, 2);
    // A transient endpoint has a stem to a fair component, but is no seed.
    miss(&MODEL.replace("within(1)", "within(0)"), &[0, 1], 0, 1);
    let late_trigger =
        MODEL.replace("within(1)", "within(0)").replace("Bool { self.n == 0", "Bool { self.n == 1");
    miss(&late_trigger, &[0, 1, 2], 1, 1);
    assert_eq!(run(&late_trigger.replace("self.n == 2", "self.n == 1")), Decision::Holds);
}

#[test]
fn parking_and_changing_cycle_have_different_cuts() {
    let parked = MODEL.replace("State { n: if self.n == 0 { 1 } else { 2 } }", "self");
    miss(&parked, &[0], 0, 0);
    let cycle = MODEL
        .replace("if self.n == 0 { 1 } else { 2 }", "1 - self.n")
        .replace("within(1)", "within(2)");
    miss(&cycle, &[0, 1, 0, 1], 0, 3);
    // The second action is enabled only at 1, and never taken. Idle at 0
    // would satisfy both duties if a changing exit could be ignored.
    let weak = cycle.replace("weakly_fair(State::next)", "weakly_fair(State::outside)");
    miss(&weak, &[0, 1, 0, 1], 0, 3);
    let strong = weak.replace("weakly_fair(State::outside)", "strongly_fair(State::outside)");
    assert_eq!(run(&strong), Decision::Unverified);
    let both = strong.replace("strongly_fair(", "weakly_fair(State::next), strongly_fair(");
    assert_eq!(run(&both), Decision::Unverified);
}

#[test]
fn a_stem_take_cannot_discharge_a_loop_duty() {
    let stem = MODEL
        .replace("if self.n == 0 { 1 } else { 2 }", "if self.n == 2 { 1 } else { self.n + 1 }")
        .replace(
            "require self.n == 1; State { n: 9 }",
            "State { n: if self.n == 0 { 1 } else { 9 } }",
        )
        .replace("weakly_fair(State::next)", "weakly_fair(State::outside)");
    assert_eq!(run(&stem), Decision::Unverified);
    miss(
        &stem.replace("weakly_fair(State::outside)", "strongly_fair(State::next)"),
        &[0, 1, 2],
        0,
        2,
    );
}

#[test]
fn unrelated_trap_blocks_success_but_not_a_later_miss() {
    let fork=MODEL.replace("State { n: if self.n == 0 { 1 } else { 2 } }","if self.n == 0 { any { State { n: 3 }, State { n: 1 } } } else if self.n == 1 { State { n: 2 } } else { self }")
        .replace("require self.n == 1","require self.n == 3")
        .replace("weakly_fair(State::next)","weakly_fair(State::outside)");
    miss(&fork, &[0, 1, 2], 0, 2);
    assert_eq!(run(&fork.replace("within(1)", "within(2)")), Decision::Unverified);
    let timely = fork.replace("self.n == 2", "self.n != 0");
    assert_eq!(run(&timely), Decision::Unverified);
    assert_eq!(
        run(&timely.replace("weakly_fair(State::outside)", "weakly_fair(State::next)")),
        Decision::Holds
    );
    for source in [fork, timely] {
        for broken in [
            source
                .replace("self.n == 2", "2 / (3 - self.n) == 2")
                .replace("self.n != 0", "2 / (3 - self.n) != 0"),
            source.replace("n: 9", "n: 1 / (self.n - 3)"),
        ] {
            let result = run(&broken);
            assert!(
                matches!(
                    result,
                    Decision::Stopped(Outcome::Error { kind: ErrorKind::Undefined, .. })
                ),
                "{result:?}"
            );
        }
    }
}

#[test]
fn every_written_duty_requires_instances_and_complete_answers() {
    let quantified = MODEL.replace(
        "weakly_fair(State::next)",
        "weakly_fair(State::next), all i in 2..=2 { strongly_fair(fn(s: State) { s.move_to(i) }) }",
    );
    miss(&quantified, &[0, 1, 2], 0, 2);
    assert_eq!(run(&quantified.replace("2..=2", "2..=3")), Decision::Unverified);
    assert!(matches!(
        run(&quantified.replace("2..=2", "3..=2")),
        Decision::Stopped(Outcome::Error { kind: ErrorKind::Fairness, .. })
    ));
    let fault = MODEL
        .replace(
            "require self.n == 1; State { n: 9 }",
            "any { State { n: 9 }, State { n: 1 / (self.n - 1) } }",
        )
        .replace("weakly_fair(State::next)", "weakly_fair(State::outside)");
    assert!(matches!(
        run(&fault),
        Decision::Stopped(Outcome::Error { kind: ErrorKind::Undefined, .. })
    ));
}

#[test]
fn unsupported_partial_and_unsafe_graphs_give_no_answer() {
    let program = spock_types::load("test.spock", MODEL, Some("m")).unwrap();
    let limited = Options { workers: 1, max_distinct: Some(1), ..Options::exact() };
    assert!(matches!(
        check(&program, &limited),
        Decision::Stopped(Outcome::Error { kind: ErrorKind::Budget, .. })
    ));
    let empty = MODEL.replace("State { n: 0 }", "require false; State { n: 0 }");
    assert!(matches!(
        run(&empty),
        Decision::Stopped(Outcome::Error { kind: ErrorKind::EmptyInit, .. })
    ));
    let unsafe_model = MODEL.replace("properties =", "invariants = [State::start]; properties =");
    assert!(matches!(run(&unsafe_model), Decision::Stopped(Outcome::InvariantViolated { .. })));
    for setting in ["constraints = [State::start];", "view = State::done;"] {
        let source = MODEL.replace("properties =", &format!("{setting} properties ="));
        assert!(matches!(
            run(&source),
            Decision::Stopped(Outcome::Error { kind: ErrorKind::Internal, .. })
        ));
    }
}
