//! Spock's engine (RFD0004): it compiles a checked model, a [`spock_ir::Program`], to
//! register bytecode over machine words, and checks it breadth first on every core, with one
//! lock-free set of the states seen so far.

pub mod cert;
pub mod cover;
pub mod fair_deadline;
pub mod hash;
#[cfg(feature = "experimental-history-goals")]
pub mod history;
pub mod memory;
pub mod probability;
pub mod report;
pub mod requires;
pub mod seen;
pub(crate) mod store;
pub mod word;
pub mod writes;

mod bitvec;
pub(crate) mod branch;
pub(crate) mod clock;
pub(crate) mod code;
pub(crate) mod compile;
pub(crate) mod float;
pub(crate) mod hoist;
pub(crate) mod layout;
pub(crate) mod live;
pub(crate) mod order;
pub(crate) mod pack;
pub(crate) mod past;
pub(crate) mod por;
pub(crate) mod properties;
pub(crate) mod rational;
pub(crate) mod rt;
pub(crate) mod search;
pub(crate) mod split;
pub(crate) mod symmetry;
pub(crate) mod text;
pub(crate) mod threads;
pub mod trace;
pub(crate) mod types;
pub(crate) mod vm;
pub mod walk;

pub use report::{
    Arm, ArmKind, Coverage, Ending, Options, Outcome, Report, SearchStats, State, Status, Value,
    Witness, WitnessKind,
};
pub use rt::{ErrorKind, MAX_ELEMENTS};
pub use search::nonvacuity;
pub use search::{RawScalar, RawSeed, RawSeedResult, Seed};

/// What runs a model's compiled code (RFD0004, RFD0011). Both give the same answers; the
/// machine code is faster.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Machine code, which Cranelift makes at run time. There is none in wasm, where no code
    /// may be made at run time.
    MachineCode,
    /// The VM's loop, which runs the bytecode an instruction at a time.
    Vm,
}

impl Default for Backend {
    /// In wasm, always the VM. Natively, `SPOCK_VM=1` selects the VM; unset, empty,
    /// or exactly `0` selects machine code. Other nonempty values also select the VM.
    fn default() -> Backend {
        let wasm = cfg!(target_family = "wasm");
        let flag = if wasm { None } else { std::env::var_os("SPOCK_VM") };
        Self::automatic(wasm, flag.as_deref())
    }
}

impl Backend {
    fn automatic(wasm: bool, flag: Option<&std::ffi::OsStr>) -> Self {
        if wasm || flag.is_some_and(|value| !value.is_empty() && value != "0") {
            Self::Vm
        } else {
            Self::MachineCode
        }
    }
}

/// Checks `program` on `options.workers` cores. Everything the engine can't do, from a
/// construct it doesn't compile yet to an error while checking, is an [`Outcome::Error`].
pub fn check(program: &spock_ir::Program, options: &Options) -> Report {
    search::check_tiered(program, options, Backend::default())
}

/// Experimental single-query fair past safety. Requires the unreduced graph.
pub fn check_fair_past(program: &spock_ir::Program, options: &Options) -> Report {
    search::check_fair_past(program, options)
}

/// [`check`], with the code run by `backend`.
pub fn check_on(program: &spock_ir::Program, options: &Options, backend: Backend) -> Report {
    search::check(program, options, backend)
}

/// [`check`], and then, if nothing was violated, the actions of `next` with a shortest
/// behavior ending in a step of each, and those no reachable state takes (RFD0008, slice 4).
/// The coverage is `None` when the check found a problem; a model it can't cover yet (one with
/// constraints) is an [`Outcome::Error`]. Under a symmetry each witness is a real behavior,
/// with the atoms the search found it with, and an action is reached up to a renaming.
pub fn cover_actions(program: &spock_ir::Program, options: &Options) -> (Report, Option<Coverage>) {
    search::cover_actions(program, options, Backend::default())
}

/// [`check`], and then, if nothing was violated, a certificate that the model refines its
/// `request.refinement`th spec (F0014), or why there is none, in `request.found`.
pub fn certify(program: &spock_ir::Program, options: &Options, request: &cert::Request) -> Report {
    search::certify(program, options, Backend::default(), request)
}

/// The states that a finished search kept ([`check_states`]).
#[cfg(feature = "experimental-state-set")]
#[derive(Debug, Clone, Default, serde::Serialize)]
pub struct StateSet {
    /// Whether `constraints` or `step_constraints` bounded the search. If so, `nodes` has only
    /// the states reached through starts and steps that they admit. The search checked the
    /// invariants on every state that it left out.
    pub constrained: bool,
    pub nodes: Vec<spock_ir::Value>,
}

/// [`check`], and then, if nothing was violated, every state that the search kept when there are
/// at most `limit` of them. There are none for a model with a symmetry or a view, which keep one
/// state of each class. No graph is kept, and no flattening or reduction applies.
#[cfg(feature = "experimental-state-set")]
pub fn check_states(
    program: &spock_ir::Program,
    options: &Options,
    limit: usize,
) -> (Report, Option<StateSet>) {
    let (report, evidence) = check_state_evidence(program, options, limit);
    let states = match evidence {
        Some(StateEvidence::Closed(set)) => Some(set),
        _ => None,
    };
    (report, states)
}

/// Evidence tied to the outcome of an unreduced search. Neither an excluded
/// initial state nor an admitted violation supplies an excluded edge.
#[cfg(feature = "experimental-state-set")]
pub enum StateEvidence {
    Closed(StateSet),
    /// The declared invariant index on a pruned successor whose parent
    /// finished enumerating Next without a fault.
    ExcludedInvariant(usize),
}

/// Like [`check_states`], retaining the boundary of an invariant failure too.
#[cfg(feature = "experimental-state-set")]
pub fn check_state_evidence(
    program: &spock_ir::Program,
    options: &Options,
    limit: usize,
) -> (Report, Option<StateEvidence>) {
    search::check_states(program, options, Backend::default(), limit)
}

/// A random walk through `program`'s model ([`walk`]): the initial states are checked as
/// `check` checks them, then no state is explored but the walk's. The walk, or why there is
/// none, is left in `walk.found`.
pub fn walk(program: &spock_ir::Program, options: &Options, walk: &walk::Walk) -> Report {
    search::walk(program, options, Backend::default(), walk)
}

/// Many walks of `program`'s model ([`walk::Walks`]), with one compilation and one check of
/// the initial states: each walk, and the report a [`walk`] of it alone would give, goes to
/// `walks.each` as it ends. The report returned is the run's: the initial states' answer, or
/// what stopped the run.
pub fn walks(program: &spock_ir::Program, options: &Options, walks: &walk::Walks<'_>) -> Report {
    search::walks(program, options, Backend::default(), walks)
}

/// [`check`], and each arm of the model's decisions (an `if` that isn't a `require`, a
/// `match`) with whether some reachable state's step took it. An arm in a function inlined
/// in several places is one arm, at its place in the source. An arm the compiler decided
/// (a closed expression worked out before the search) is never taken.
pub fn check_arms(program: &spock_ir::Program, options: &Options) -> (Report, Vec<(Arm, bool)>) {
    search::check_arms(program, options, Backend::default())
}

/// [`walk`], and each arm with whether a successor of a state the walk visited took it:
/// every successor of each visited state counts, not only the one the walk chose.
pub fn walk_arms(
    program: &spock_ir::Program,
    options: &Options,
    walk: &walk::Walk,
) -> (Report, Vec<(Arm, bool)>) {
    search::walk_arms(program, options, Backend::default(), walk)
}

/// The shortest behaviors to the states a replay of `reach`'s inputs goes through
/// ([`walk::Reach`]): the initial states are checked as `check` checks them, the inputs
/// replayed, then the levels searched until each of those states is found. What it found is
/// left in `reach.found`; the report says why the search stopped short, if it did.
pub fn reach(program: &spock_ir::Program, options: &Options, reach: &walk::Reach<'_>) -> Report {
    search::reach(program, options, Backend::default(), reach)
}

/// Replays a case ([`walk::Replay`]): the initial states are checked as `check` checks them,
/// then the case's inputs are replayed from each until one agrees with what the case expects of
/// every input. Where the model disagrees is left in `replay.found`.
pub fn replay(program: &spock_ir::Program, options: &Options, replay: &walk::Replay<'_>) -> Report {
    search::replay(program, options, Backend::default(), replay)
}

/// Evaluates `program`'s constants, assumptions, and initial states (checking `TypeOK`,
/// invariants, and state constraints on every initial state with full TLC parity), returning
/// either a finished [`Report`] or the decoded constants and initial frontier states for an
/// alternate backend (such as `spock_gpu`).
pub fn seed(program: &spock_ir::Program, options: &Options) -> Seed {
    search::seed(program, options, Backend::default())
}

/// Like [`seed`], passing a read-only [`RawSeed`] view of the engine's initial frontier to `f`
/// so callers (such as `spock_gpu`) can inspect and bit-pack states directly without
/// materializing `Vec<Vec<spock_ir::Value>>`.
pub fn seed_with<R: Send>(
    program: &spock_ir::Program,
    options: &Options,
    f: impl FnOnce(RawSeedResult<'_>) -> R + Send,
) -> R {
    search::seed_with(program, options, Backend::default(), f)
}

/// Checks a trace of a system's run against `program`'s model (RFD0008): whether some
/// behavior of the model matches every event of `trace`, and if none does, the first event no
/// behavior explains and why. Everything that stops the check before it has an answer is a
/// [`trace::Outcome::Error`].
pub fn validate(
    program: &spock_ir::Program,
    trace: &spock_ir::Trace,
    options: &trace::Options,
) -> trace::Report {
    validate_on(program, trace, options, Backend::default())
}

/// [`validate`], with the code run by `backend`.
pub fn validate_on(
    program: &spock_ir::Program,
    trace: &spock_ir::Trace,
    options: &trace::Options,
    backend: Backend,
) -> trace::Report {
    crate::trace::validate(program, trace, options, backend)
}

/// Checks several logs of one run against `program`'s model (RFD0008, slice 3): whether some
/// behavior of the model matches some interleaving of their events that keeps each log's order
/// and every edge between them. Every such interleaving is searched, so a rejection is as exact
/// as [`validate`]'s.
pub fn validate_logs(
    program: &spock_ir::Program,
    logs: &spock_ir::Logs,
    options: &trace::Options,
    search: trace::Search,
) -> trace::LogsReport {
    crate::trace::validate_logs(program, logs, options, search, Backend::default(), false)
}

/// [`validate_logs`], measuring the search too: its [`trace::Stats`], with a second, reduced
/// breadth first search to bound what a partial-order reduction could save (F0002). The
/// answer is the unmeasured search's; its time and `generated` include the measuring.
pub fn validate_logs_stats(
    program: &spock_ir::Program,
    logs: &spock_ir::Logs,
    options: &trace::Options,
    search: trace::Search,
) -> trace::LogsReport {
    crate::trace::validate_logs(program, logs, options, search, Backend::default(), true)
}

#[cfg(test)]
mod backend_tests {
    use std::ffi::OsStr;

    use super::Backend;

    #[test]
    fn native_vm_flag_is_off_when_unset_empty_or_zero() {
        for flag in [None, Some(""), Some("0")] {
            assert_eq!(Backend::automatic(false, flag.map(OsStr::new)), Backend::MachineCode);
        }
    }

    #[test]
    fn native_vm_flag_accepts_nonempty_values_other_than_zero() {
        for flag in ["1", "true", "legacy", "00"] {
            assert_eq!(Backend::automatic(false, Some(OsStr::new(flag))), Backend::Vm);
        }
    }

    #[test]
    fn wasm_always_selects_vm() {
        for flag in [None, Some(""), Some("0"), Some("1")] {
            assert_eq!(Backend::automatic(true, flag.map(OsStr::new)), Backend::Vm);
        }
    }
}

#[cfg(all(test, feature = "experimental-state-set"))]
mod state_set_tests {
    use super::{ErrorKind, Options, Outcome, Report, StateSet, Value, check, check_states};

    /// Counts up from 0, or from 0 and 5. `leap` also jumps from 0 to 7.
    const SPEC: &str = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action init_two() -> State { let x = one_of({0, 5}); State { x } }
            action next(self) -> State { require self.x < 9; State { x: self.x + 1 } }
            action leap(self) -> State { any { self.next(), self.jump() } }
            action jump(self) -> State { require self.x == 0; State { x: 7 } }
            fn small(self) -> Bool { self.x < 3 }
            fn below_ten(self) -> Bool { self.x < 10 }
            fn below_four(self) -> Bool { self.x < 4 }
            fn to_small(self, next: State) -> Bool { next.x < 3 }
            fn by_one(self, next: State) -> Bool { next.x == self.x + 1 }
            fn same(self) -> State { self }
        }
        model plain {
            init = State::init_two; next = State::leap; deadlock = false;
            invariants = [State::below_ten];
        }
        model state { ..plain; constraints = [State::small]; }
        model step { ..plain; init = State::init; step_constraints = [State::to_small]; }
        model edge { ..step; step_constraints = [State::by_one]; constraints = [State::below_four]; }
        model hidden { ..state; invariants = [State::small]; }
        model hidden_step { ..step; invariants = [State::small]; }
        model viewed { ..state; view = State::same; }";

    const SYMMETRIC: &str = "type Proc;
        struct State { on: Map<Proc, Bool> }
        impl State {
            action init() -> State { State { on: { p -> false for p: Proc } } }
            action next(self) -> State {
                any p: Proc { require !self.on[p]; State { on: self.on.update(p, true) } }
            }
            fn some_off(self) -> Bool { exists p: Proc { !self.on[p] } }
            fn fine(self) -> Bool { true }
        }
        model whole {
            type Proc = {a, b};
            init = State::init; next = State::next; deadlock = false;
            invariants = [State::fine]; constraints = [State::some_off];
        }
        model reduced { ..whole; symmetry = [Proc]; }";

    fn load(source: &str, model: &str) -> spock_ir::Program {
        spock_types::load("test.spock", source, Some(model))
            .unwrap_or_else(|d| panic!("{}", d.render("test.spock", source)))
    }

    fn options(workers: usize) -> Options {
        Options { workers, progress: false, max_distinct: Some(1_000), ..Options::default() }
    }

    fn export(source: &str, model: &str, limit: usize) -> (Report, Option<StateSet>) {
        let program = load(source, model);
        let (one, set) = check_states(&program, &options(1), limit);
        let (four, same) = check_states(&program, &options(4), limit);
        let summary = |r: &Report| (r.outcome.clone(), r.distinct, r.generated, r.depth);
        assert_eq!(summary(&one), summary(&four), "{model}");
        assert_eq!(set.is_some(), same.is_some(), "{model}");
        // The export is the ordinary check with its states written down, and nothing else.
        let ordinary = check(&program, &options(1));
        assert_eq!(summary(&one), summary(&ordinary), "{model}");
        (one, set)
    }

    /// The values of `x` in the exported states, in order.
    fn numbers(set: &StateSet) -> Vec<i64> {
        let mut found: Vec<i64> = set
            .nodes
            .iter()
            .map(|state| match state {
                Value::Struct(_, fields) => match fields[..] {
                    [Value::Int(x)] => x,
                    _ => panic!("fields {fields:?}"),
                },
                other => panic!("state {other:?}"),
            })
            .collect();
        found.sort_unstable();
        found
    }

    #[test]
    fn a_set_holds_the_states_that_the_constraints_keep_and_says_so() {
        for (model, constrained, states) in [
            ("plain", false, (0..10).collect::<Vec<_>>()),
            // The start 5 and the jump to 7 are excluded, and so is what follows them.
            ("state", true, vec![0, 1, 2]),
            ("step", true, vec![0, 1, 2]),
            // Both kinds at once. The step from 3 to 4 passes the one and 4 fails the other.
            ("edge", true, vec![0, 1, 2, 3]),
        ] {
            let (report, set) = export(SPEC, model, 100);
            assert_eq!(report.outcome, Outcome::Ok, "{model}");
            let set = set.unwrap_or_else(|| panic!("no set for {model}"));
            assert_eq!((set.constrained, numbers(&set)), (constrained, states), "{model}");
            assert_eq!(set.nodes.len() as u64, report.distinct, "{model}");
        }
    }

    #[test]
    fn a_step_constraint_reads_the_source_of_the_step() {
        // From 5 the step to 6 is admitted, and the jump from 0 to 7 is not. Yet 7 is reached
        // from 6, so the set must have it.
        let source = SPEC.replace(
            "model step {",
            "model far { ..plain; step_constraints = [State::by_one]; } model step {",
        );
        let (_, set) = export(&source, "far", 100);
        let set = set.expect("a set");
        assert!(set.constrained);
        assert_eq!(numbers(&set), (0..10).collect::<Vec<_>>());
    }

    fn assert_no_root(source: &str, generated: u64) {
        let program = load(source, "plain");
        for workers in [1, 4] {
            let (report, evidence) = super::check_state_evidence(&program, &options(workers), 100);
            assert!(
                matches!(report.outcome, Outcome::Error { kind: ErrorKind::EmptyInit, .. }),
                "{report:?}, evidence present: {}",
                evidence.is_some()
            );
            assert_eq!((report.distinct, report.generated, report.depth), (0, generated, 0));
            assert!(evidence.is_none());
        }
    }

    #[test]
    fn capture_rejects_zero_generated_starts() {
        assert_no_root(&SPEC.replace("let x = one_of", "require false; let x = one_of"), 0);
    }

    #[test]
    fn capture_rejects_all_excluded_starts() {
        let source = SPEC.replace("model plain {", "model plain { constraints = [State::neither];");
        let source =
            format!("{source} impl State {{ fn neither(self) -> Bool {{ self.x == 1 }} }}");
        assert_no_root(&source, 2);
    }

    #[test]
    fn an_excluded_state_that_breaks_an_invariant_leaves_no_set() {
        for model in ["hidden", "hidden_step"] {
            let (report, set) = export(SPEC, model, 100);
            assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{model}");
            assert!(set.is_none(), "{model}");
        }
    }

    #[test]
    fn only_a_failure_beyond_an_admitted_prefix_has_excluded_edge_evidence() {
        let source = format!(
            "{SPEC}
            model admitted {{ ..plain; init = State::init; next = State::next;
                constraints = [State::below_four]; invariants = [State::small]; }}
            model pruned {{ ..admitted; constraints = [State::small];
                invariants = [State::below_ten, State::small]; }}"
        );
        for (model, expected) in [
            ("hidden", None), // excluded initial state
            ("admitted", None),
            ("pruned", Some(1)),
            ("hidden_step", Some(0)),
        ] {
            let program = load(&source, model);
            for workers in [1, 4] {
                let (report, evidence) =
                    super::check_state_evidence(&program, &options(workers), 100);
                assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{model}");
                let index = match evidence {
                    Some(super::StateEvidence::ExcludedInvariant(index)) => Some(index),
                    Some(super::StateEvidence::Closed(_)) => panic!("closed graph for {model}"),
                    None => None,
                };
                assert_eq!(index, expected, "{model}");
            }
        }
    }

    #[test]
    fn a_constrained_set_is_exported_at_the_limit_and_not_one_state_past_it() {
        for model in ["state", "step"] {
            assert_eq!(export(SPEC, model, 3).1.map(|set| set.nodes.len()), Some(3), "{model}");
            assert!(export(SPEC, model, 2).1.is_none(), "{model}");
        }
    }

    #[test]
    fn a_symmetry_or_a_view_still_leaves_no_set() {
        assert_eq!(export(SYMMETRIC, "whole", 100).1.map(|set| set.nodes.len()), Some(3));
        for (source, model) in [(SYMMETRIC, "reduced"), (SPEC, "viewed")] {
            let (report, set) = export(source, model, 100);
            assert_eq!(report.outcome, Outcome::Ok, "{model}");
            assert!(set.is_none(), "{model}");
        }
    }
}
