//! Regression test for P1-T: a single state or small frontier emitting > 2^20 new successors
//! must grow the seen set between flushed batches instead of panicking with "the seen set is full".

use crate::common;

use spock_engine::{Options, Outcome, check};

const SRC: &str = r#"
struct State { phase: 0..=2, k: 0..=31, a: 0..=255, b: 0..=255 }
impl State {
    action init() -> State { State { phase: 0, k: 0, a: 0, b: 0 } }
    action burst(self) -> State {
        require self.phase == 0;
        any k in 0..=15, a in 0..=255, b in 0..=255 { State { phase: 1, k, a, b } }
    }
    action split(self) -> State {
        require self.phase == 0;
        any k in 0..=31 { State { phase: 1, k, a: 0, b: 0 } }
    }
    action fan(self) -> State {
        require self.phase == 1;
        any a in 0..=255, b in 0..=255 { Self { ..self, phase: 2, a, b } }
    }
    action fan_next(self) -> State { any { self.split(), self.fan() } }
}
model one { init = State::init; next = State::burst; deadlock = false; }
model fan { init = State::init; next = State::fan_next; deadlock = false; }
"#;

#[test]
fn p1t_seen_set_grows_mid_state_1w_and_12w() {
    for workers in [1usize, 12] {
        // Disable COI/POR so the dead range fields `k, a, b` are retained and actually stress
        // mid-state seen-set growth past 2^20 entries.
        let opts = Options { workers, coi: false, por: false, ..Options::default() };

        let one = common::load(SRC, "one");
        let rep = check(&one, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "one ({workers}w)");
        assert_eq!(rep.distinct, 1_048_577, "one ({workers}w)");
        assert_eq!(rep.depth, 2, "one ({workers}w)");

        let fan = common::load(SRC, "fan");
        let rep = check(&fan, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "fan ({workers}w)");
        assert_eq!(rep.distinct, 2_097_185, "fan ({workers}w)");
        assert_eq!(rep.depth, 3, "fan ({workers}w)");
    }
}

#[test]
fn a_late_parent_in_a_wide_level_keeps_its_trace_and_counts() {
    use spock_engine::{Backend, Value, check_on};

    // The first expansion is inline. The next one can switch arenas, and
    // parallel workers can discover its children out of parent order.
    let program = common::load(
        r#"
        struct State { phase: Int, n: Int }
        impl State {
            action init() -> State { State { phase: 0, n: 0 } }
            action next(self) -> State {
                if self.phase == 0 {
                    any n in 0..512 { State { phase: 1, n } }
                } else {
                    State { ..self, phase: self.phase + 1 }
                }
            }
            fn valid(self) -> Bool { self.phase < 3 || self.n != 399 }
        }
        model m { init = State::init; next = State::next; invariants = [State::valid]; }
        "#,
        "m",
    );
    for backend in [Backend::Vm, Backend::MachineCode] {
        for workers in [1, 4] {
            let options = Options { workers, ..Options::exact() };
            let report = check_on(&program, &options, backend);
            assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }));
            assert_eq!((report.distinct, report.generated, report.depth), (1425, 1425, 4));
            let trace = report.outcome.trace();
            assert_eq!(trace.len(), 4);
            for (phase, step) in trace.iter().enumerate().skip(1) {
                assert_eq!(step.fields, [Value::Int(phase as i64), Value::Int(399)]);
            }
        }
    }
}
