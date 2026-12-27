//! Regression tests for all 6 soundness audit findings (3896c05):
//! 1. EPR universal witness counting under concrete universal quantifiers (`epr.rs`)
//! 2. COI range-parameter soundness (`coi.rs`)
//! 3. Ghost COI fairness preservation (`coi.rs`) + lasso closing-edge replay (`search.rs`)
//! 4. POR disabled-arm closure preserving error dependencies through `#ghost` fields (`por.rs`)
//! 5. SMT `replace_ident` skipping quoted string literals (`prove.rs`)
//! 6. SMT `choose` over `Map` matching RFD0001 `(key, value)` pair ordering (`encode.rs`)

use spock_engine::{
    Ending, ErrorKind, Options as EngineOptions, Outcome as EngineOutcome, check as engine_check,
};
use spock_ir::Program;
use spock_smt::{
    CtiReachability, ProveOptions, ProveOutcome, SymbolicOptions, SymbolicOutcome, TriageOptions,
    check_symbolic, prove, triage_failure_ctis,
};

fn load(source: &str, model: &str) -> Program {
    spock_types::load_all("audit.spock", source, Some(model))
        .unwrap_or_else(|e| panic!("load failed: {e:#?}"))
}

fn load_abstract(source: &str, model: &str) -> Program {
    spock_types::load_abstract("audit.spock", source, Some(model))
        .unwrap_or_else(|e| panic!("load_abstract failed: {e:#?}"))
}

#[test]
fn audit_1_epr_counts_existential_witnesses_per_concrete_universal_instantiation() {
    let src = r#"
type Node;
struct State { seen: Set<Node>, bad: Bool }
impl State {
  action init() -> State { any n: Node { State { seen: {n}, bad: false } } }
  action next(self) -> State {
    require all flag: Bool { exists n: Node { (n in self.seen) == flag } };
    State { ..self, bad: true }
  }
  fn safe(self) -> Bool { !self.bad }
}
model every {
  init = State::init;
  next = State::next;
  invariants = [State::safe];
  deadlock = false;
}
model two {
  ..every;
  type Node = {a, b};
}
"#;
    // Concrete model `two` violates `safe` in 1 step.
    let concrete = load(src, "two");
    let c_rep = engine_check(&concrete, &EngineOptions::exact());
    assert!(
        matches!(c_rep.outcome, EngineOutcome::InvariantViolated { .. }),
        "expected concrete violation, got {c_rep:?}"
    );

    // Abstract model `every` MUST NOT falsely prove `safe`!
    let abs = load_abstract(src, "every");
    let p_rep = prove(&abs, &ProveOptions::default());
    assert_ne!(
        p_rep.outcome,
        ProveOutcome::Proved,
        "EPR falsely proved universal safety on 1-node cutoff: {p_rep:#?}"
    );
}

#[test]
fn audit_2_coi_does_not_trust_unchecked_range_parameters() {
    let src = r#"
type Bit = 0..=1;
struct State { failed: Bool, bit: Bit }
impl State {
  action init() -> State { State { failed: false, bit: 0 } }
  action set(self, v: Bit) -> State { State { ..self, bit: v } }
  action next(self) -> State { self.set(2) }
  fn ok(self) -> Bool { !self.failed }
}
model m {
  init = State::init;
  next = State::next;
  invariants = [State::ok];
  deadlock = false;
}
"#;
    let p = load(src, "m");
    let exact = engine_check(&p, &EngineOptions::exact());
    let default = engine_check(&p, &EngineOptions::default());
    assert!(
        matches!(exact.outcome, EngineOutcome::InvariantViolated { .. }),
        "exact should catch out-of-range State.bit = 2, got {exact:?}"
    );
    assert!(
        matches!(default.outcome, EngineOutcome::InvariantViolated { .. }),
        "default COI must also catch out-of-range State.bit = 2, got {default:?}"
    );
    let p_rep = prove(&p, &ProveOptions::default());
    assert_ne!(
        p_rep.outcome,
        ProveOutcome::Proved,
        "prove must not falsely prove with COI dropping bit: {p_rep:#?}"
    );
}

#[test]
fn audit_3a_ghost_coi_preserves_weakly_fair_verdict() {
    let src = r#"
struct State { done: Bool, #bit: Bool }
impl State {
  action init() -> State { State { done: false, #bit: false } }
  action spin(self) -> State { State { done: false, #bit: !self.#bit } }
  action finish(self) -> State { State { ..self, done: true } }
  action next(self) -> State { any { self.spin(), self.finish() } }
  fn is_done(self) -> Bool { self.done }
}
model m {
  init = State::init;
  next = State::next;
  fairness = [weakly_fair(State::next)];
  properties = [eventually(State::is_done)];
  deadlock = false;
}
"#;
    let p = spock_types::load_ghost_fixture("audit.spock", src, "m").unwrap();
    let exact = engine_check(&p, &EngineOptions::exact());
    let with_coi = engine_check(&p, &EngineOptions { coi: true, ..EngineOptions::exact() });
    assert!(
        matches!(exact.outcome, EngineOutcome::TemporalViolated { .. }),
        "exact should violate eventually(done), got {exact:?}"
    );
    assert!(
        matches!(with_coi.outcome, EngineOutcome::TemporalViolated { .. }),
        "COI must preserve TemporalViolated under weakly_fair, got {with_coi:?}"
    );
}

#[test]
fn audit_3b_coi_lasso_replay_closes_full_concrete_cycle() {
    let src = r#"
struct State { lit: Bool, #bit: Bool }
impl State {
  action init() -> State { State { lit: false, #bit: false } }
  action next(self) -> State {
    State {
      lit: !self.lit,
      #bit: if self.lit { !self.#bit } else { self.#bit },
    }
  }
  fn never_done(self) -> Bool { false }
}
model m {
  init = State::init;
  next = State::next;
  fairness = [weakly_fair(State::next)];
  properties = [eventually(State::never_done)];
  deadlock = false;
}
"#;
    let p = spock_types::load_ghost_fixture("audit.spock", src, "m").unwrap();
    // Confirm COI actually projects `#bit` out (since `lit: !self.lit` provably changes),
    // exercising `replay_coi_trace`'s closing-edge unrolling.
    let coi = spock_ir::coi::project_dead_fields(&p);
    assert!(coi.is_some(), "expected ghost-only COI to project #bit");
    for (coi, distinct) in [(false, 4), (true, 2)] {
        let report = engine_check(&p, &EngineOptions { coi, ..EngineOptions::exact() });
        assert_eq!(report.distinct, distinct, "COI enabled: {coi}");
        let EngineOutcome::TemporalViolated { trace, ending: Ending::Back { to, step }, .. } =
            report.outcome
        else {
            panic!("expected TemporalViolated with Ending::Back, got {:?}", report.outcome);
        };
        // Concrete cycle is (false,false) -> (true,false) -> (false,true) -> (true,true) -> (false,false):
        // 4 distinct states, closing edge fields MUST equal trace[to].fields!
        assert_eq!(trace.len(), 4, "concrete lasso must unroll to 4 states, got {trace:#?}");
        assert_eq!(
            step.fields, trace[to].fields,
            "closing edge must match trace[{to}] in ALL fields (including #bit)"
        );
    }
}

#[test]
fn audit_4_por_preserves_ghost_error_dependencies() {
    let src = r#"
struct State { locked: Bool, #d: 0..=1 }
impl State {
  action init() -> State { State { locked: false, #d: 1 } }
  action clear(self) -> State { State { ..self, #d: 0 } }
  action lock(self) -> State { State { ..self, locked: true } }
  action test(self) -> State {
    require !self.locked;
    let n = 1 / self.#d;
    require false;
    State { ..self, #d: n }
  }
  action next(self) -> State { any { self.clear(), self.lock(), self.test() } }
  fn ok(self) -> Bool { true }
}
model m {
  init = State::init;
  next = State::next;
  invariants = [State::ok];
  deadlock = false;
}
"#;
    let p = spock_types::load_ghost_fixture("audit.spock", src, "m").unwrap();
    for por in [false, true] {
        let report = engine_check(&p, &EngineOptions { por, ..EngineOptions::exact() });
        assert!(
            matches!(&report.outcome, EngineOutcome::Error { kind: ErrorKind::Undefined, message, .. }
                if message.contains("division by zero")),
            "must catch division by zero after clear with POR enabled={por}, got {report:?}"
        );
    }
}

#[test]
fn audit_5_smt_replace_ident_does_not_rewrite_quoted_strings() {
    let src1 = r#"
struct State { s: String }
impl State {
  action init() -> State { State { s: "s_next" } }
  action next(self) -> State { self }
  fn bad_inv(self) -> Bool { self.s == "s_cur" && self.s.len() > 0 }
}
model m {
  init = State::init;
  next = State::next;
  invariants = [State::bad_inv];
  deadlock = false;
}
"#;
    let p1 = load(src1, "m");
    let p1_rep = prove(&p1, &ProveOptions::default());
    assert_ne!(
        p1_rep.outcome,
        ProveOutcome::Proved,
        "prove must not rewrite \"s_next\" / \"s_cur\" inside quoted strings: {p1_rep:#?}"
    );

    let src2 = r#"
struct State { s: String }
impl State {
  action init() -> State { State { s: "start" } }
  action next(self) -> State { State { s: "s_cur" } }
  fn not_scur(self) -> Bool { self.s != "s_cur" }
}
model m {
  init = State::init;
  next = State::next;
  invariants = [State::not_scur];
  deadlock = false;
}
"#;
    let p2 = load(src2, "m");
    let sym = check_symbolic(&p2, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
    assert!(
        matches!(sym.outcome, SymbolicOutcome::InvariantViolated { .. }),
        "symbolic depth 1 must detect State.s == \"s_cur\", got {sym:#?}"
    );
}

#[test]
fn audit_6_smt_choose_over_map_matches_cpu_pair_order() {
    let src = r#"
struct State { m: Map<0..=2, Bool> }
impl State {
  action init() -> State {
    let m = choose m: Map<0..=2, Bool> {
      m == {0 -> true, 1 -> false} || m == {0 -> false, 2 -> false}
    };
    State { m }
  }
  action next(self) -> State { self }
  fn expects_first_map(self) -> Bool { self.m == {0 -> true, 1 -> false} }
  fn expects_least_map(self) -> Bool { self.m == {0 -> false, 2 -> false} }
}
model wrong_inv {
  init = State::init;
  next = State::next;
  invariants = [State::expects_first_map];
  deadlock = false;
}
model right_inv {
  init = State::init;
  next = State::next;
  invariants = [State::expects_least_map];
  deadlock = false;
}
"#;
    let wrong = load(src, "wrong_inv");
    assert!(matches!(
        engine_check(&wrong, &EngineOptions::exact()).outcome,
        EngineOutcome::InvariantViolated { .. }
    ));
    let p_wrong = prove(&wrong, &ProveOptions::default());
    assert_ne!(
        p_wrong.outcome,
        ProveOutcome::Proved,
        "prove must agree with CPU Map order and NOT prove wrong_inv: {p_wrong:#?}"
    );
    let sym_wrong =
        check_symbolic(&wrong, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
    assert!(
        matches!(sym_wrong.outcome, SymbolicOutcome::InvariantViolated { .. }),
        "symbolic must agree with CPU Map order and refute wrong_inv: {sym_wrong:#?}"
    );

    let right = load(src, "right_inv");
    assert_eq!(engine_check(&right, &EngineOptions::exact()).outcome, EngineOutcome::Ok);
    let p_right = prove(&right, &ProveOptions::default());
    assert_eq!(
        p_right.outcome,
        ProveOutcome::Proved,
        "prove should prove right_inv (least Map in RFD0001 order): {p_right:#?}"
    );
}

fn load_err(src: &str, model: &str) -> String {
    let errs = spock_types::load_all("audit.spock", src, Some(model))
        .expect_err("expected lowering error, but spec lowered cleanly");
    errs.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n")
}

#[test]
fn audit2_1a_ghost_steps_to_noninterference_rejected() {
    let src = r#"
struct State {
    locked: Bool,
    failed: Bool,
    #d: 0..=1,
}

impl State {
    action init() -> State {
        State { locked: false, failed: false, #d: 1 }
    }
    action lock(self) -> State {
        Self { ..self, locked: true }
    }
    action clear(self) -> State {
        Self { ..self, #d: 0 }
    }
    action test(self) -> State {
        require !self.locked;
        require steps_to(self.clear(), self);
        Self { ..self, failed: true }
    }
    action next(self) -> State {
        any {
            self.lock(),
            self.test(),
            self.clear(),
        }
    }
    fn inv(self) -> Bool { !self.failed }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let msg = load_err(src, "m");
    assert!(
        msg.to_lowercase().contains("ghost"),
        "expected ghost non-interference error for steps_to on ghost state, got: {msg}"
    );
}

#[test]
fn audit2_1b_coi_fn_return_range_not_trusted() {
    let src = r#"
type Bit = 0..=1;

struct State {
    x: Bit,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }
    fn bad(self) -> Bit {
        2
    }
    action next(self) -> State {
        let v = self.bad();
        Self { x: v }
    }
    fn ok(self) -> Bool {
        true
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    deadlock = false;
}
"#;
    let prog = load(src, "m");
    let no_coi = engine_check(&prog, &EngineOptions { coi: false, ..EngineOptions::default() });
    let with_coi = engine_check(&prog, &EngineOptions { coi: true, ..EngineOptions::default() });
    assert!(
        matches!(
            no_coi.outcome,
            EngineOutcome::InvariantViolated { .. } | EngineOutcome::Error { .. }
        ),
        "expected failure without COI, got: {:?}",
        no_coi.outcome
    );
    assert!(
        matches!(
            with_coi.outcome,
            EngineOutcome::InvariantViolated { .. } | EngineOutcome::Error { .. }
        ),
        "expected failure with COI (fn return Range type must not be trusted), got: {:?}",
        with_coi.outcome
    );
}

#[test]
fn audit2_2a_epr_rejects_duplicate_bool_keys_in_init_map() {
    let src = r#"
type Node;

struct State {
    m: Map<Bool, Bool>,
    seen: Set<Node>,
}

impl State {
    action init() -> State {
        State { m: { true -> true, true -> false }, seen: {} }
    }
    action next(self) -> State {
        self
    }
    fn inv(self) -> Bool {
        true
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load_abstract(src, "m");
    let res = prove(&prog, &ProveOptions::default());
    assert_ne!(
        res.outcome,
        ProveOutcome::Proved,
        "EPR must not prove a model with duplicate Bool keys in init map: {res:#?}"
    );
}

#[test]
fn audit2_2b_epr_rejects_negative_nat_in_state_constraint() {
    let src = r#"
type Node;

struct State {
    seen: Set<Node>,
}

impl State {
    action init() -> State {
        State { seen: {} }
    }
    action next(self) -> State {
        self
    }
    fn bad_cons(self) -> Bool {
        let z = 0;
        let x: Nat = z - 1;
        x >= 0
    }
    fn inv(self) -> Bool {
        true
    }
}

model m {
    init = State::init;
    next = State::next;
    constraints = [State::bad_cons];
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load_abstract(src, "m");
    let res = prove(&prog, &ProveOptions::default());
    assert_ne!(
        res.outcome,
        ProveOutcome::Proved,
        "EPR must not prove a model with negative Nat coercion in state constraint: {res:#?}"
    );
}

#[test]
fn audit2_2c_epr_rejects_missing_key_index_in_step_property() {
    let src = r#"
type Node;

struct State {
    m: Map<Node, Bool>,
    tick: Bool,
}

impl State {
    action init() -> State {
        State { m: {}, tick: false }
    }
    action next(self) -> State {
        Self { ..self, tick: !self.tick }
    }
    fn step_ok(self, next: State) -> Bool {
        all n: Node { next.m[n] == self.m[n] }
    }
}

model m {
    init = State::init;
    next = State::next;
    step_properties = [State::step_ok];
    deadlock = false;
}
"#;
    let prog = load_abstract(src, "m");
    let res = prove(&prog, &ProveOptions::default());
    assert_ne!(
        res.outcome,
        ProveOutcome::Proved,
        "EPR must not prove a model whose step property indexes a missing map key: {res:#?}"
    );
}

#[test]
fn audit2_3_empty_choose_followed_by_guard_fails_prove_and_symbolic() {
    let src = r#"
struct State {
    x: 0..=1,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }
    action next(self) -> State {
        let k = choose i: 0..=1 { i > 2 };
        require k == 0;
        Self { x: 1 }
    }
    fn inv(self) -> Bool {
        self.x <= 1
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load(src, "m");
    let exact = engine_check(&prog, &EngineOptions::default());
    assert!(
        matches!(exact.outcome, EngineOutcome::Error { .. }),
        "exact check should error on empty choose: {:?}",
        exact.outcome
    );
    let p = prove(&prog, &ProveOptions::default());
    assert_ne!(
        p.outcome,
        ProveOutcome::Proved,
        "prove must NOT prove empty choose followed by a guard: {p:#?}"
    );
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() });
    assert!(
        matches!(sym.outcome, SymbolicOutcome::Error { .. }),
        "symbolic check must report Error on empty choose followed by guard, got: {:?}",
        sym.outcome
    );
}

#[test]
fn audit2_4_cti_triage_abstract_next_needing_two_atoms_is_reachable() {
    let src = r#"
type Node;

struct State {
    flag: Bool,
}

impl State {
    action init() -> State {
        State { flag: false }
    }
    action next(self) -> State {
        any a: Node {
            any b: Node {
                require a != b;
                Self { flag: true }
            }
        }
    }
    fn inv(self) -> Bool {
        !self.flag
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load_abstract(src, "m");
    let res = prove(&prog, &ProveOptions::default());
    assert!(matches!(res.outcome, ProveOutcome::Failed { .. }), "invariant must fail: {res:#?}");
    let triaged = triage_failure_ctis(
        &prog,
        &res,
        &TriageOptions { max_depth: 6, ..TriageOptions::default() },
    );
    assert!(
        triaged.iter().any(|r| matches!(r, Some(CtiReachability::Reachable { .. }))),
        "CTI triage must find Reachable when next needs 2 abstract atoms absent from fields/args, got: {triaged:?}"
    );
}

// F0017: the inductive precondition admits MIN even though Init only reaches zero.
fn minus_one_program(operator: &str) -> Program {
    let src = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { State { x: self.x OP -1 } }
    fn inv(self) -> Bool { true }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    load(&src.replace("OP", operator), "m")
}

#[test]
fn audit2_5_remainder_by_minus_one_is_defined_for_every_int() {
    let p = minus_one_program("%");
    assert_eq!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved);
}

#[test]
fn audit2_5_checked_division_overflows_at_min() {
    let p = minus_one_program("/");
    let report = prove(&p, &ProveOptions::default());
    let ProveOutcome::Failed { failures } = &report.outcome else {
        panic!("expected a counterexample to induction: {report:#?}");
    };
    assert_eq!(report.unknown, 0);
    assert_eq!(failures.len(), 1);
    let failure = &failures[0];
    assert_eq!(failure.kind, spock_smt::ObligationKind::WellDefined);
    assert_eq!(failure.label, "State::next evaluation well-defined: integer overflow");
    let pre = failure.cti.pre.as_ref().expect("inductive pre-state");
    assert_eq!(pre.fields, [spock_ir::Value::Int(i64::MIN)]);
    // Bounded execution from Init must not report that inductive witness as reachable.
    let options = SymbolicOptions { depth: 1, ..SymbolicOptions::default() };
    assert_eq!(check_symbolic(&p, &options).outcome, SymbolicOutcome::Ok);
}

#[test]
fn audit2_6_hof_and_defunc_coerce_nat_arguments() {
    let src_all = r#"
fn negative(x: Nat) -> Bool { x < 0 }

struct State {
    n: Nat,
}

impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn inv(self) -> Bool {
        {self.n - 1}.all(negative)
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog_all = load(src_all, "m");
    let exact_all = engine_check(&prog_all, &EngineOptions::default());
    assert!(
        matches!(exact_all.outcome, EngineOutcome::Error { .. }),
        "expected negative Nat error in {{self.n - 1}}.all(negative), got: {:?}",
        exact_all.outcome
    );
    let prove_all = prove(&prog_all, &ProveOptions::default());
    assert_ne!(
        prove_all.outcome,
        ProveOutcome::Proved,
        "prove must not prove {{self.n - 1}}.all(negative): {prove_all:#?}"
    );

    let src_map = r#"
fn id_nat(x: Nat) -> Nat { x }

struct State {
    n: Nat,
}

impl State {
    action init() -> State {
        State { n: {-1}.map(id_nat).min() }
    }
    action next(self) -> State { self }
    fn inv(self) -> Bool { self.n >= 0 }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog_map = load(src_map, "m");
    let exact_map = engine_check(&prog_map, &EngineOptions::default());
    assert!(
        matches!(exact_map.outcome, EngineOutcome::Error { .. }),
        "expected negative Nat error in {{-1}}.map(id_nat).min(), got: {:?}",
        exact_map.outcome
    );

    let src_closure = r#"
struct State {
    n: Nat,
}

impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn inv(self) -> Bool {
        {self.n - 1}.all(fn(x: Nat) { x < 0 })
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog_closure = load(src_closure, "m");
    let exact_closure = engine_check(&prog_closure, &EngineOptions::default());
    assert!(
        matches!(exact_closure.outcome, EngineOutcome::Error { .. }),
        "expected negative Nat error in beta-reduced closure fn(x: Nat), got: {:?}",
        exact_closure.outcome
    );
}

#[test]
fn audit2_7_relation_join_option_nat_and_option_int_matches() {
    let src = r#"
struct State {
    ok: Bool,
}

impl State {
    action init() -> State {
        let k1: Option<Nat> = Some(1);
        let k2: Option<Int> = Some(1);
        let r1 = {(1, k1)};
        let r2 = {(k2, 2)};
        let joined = r1.join(r2);
        State { ok: joined == {(1, 2)} }
    }
    action next(self) -> State { self }
    fn inv(self) -> Bool { self.ok }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load(src, "m");
    let rep = engine_check(&prog, &EngineOptions::default());
    assert!(
        matches!(rep.outcome, EngineOutcome::Ok),
        "join of Option<Nat> and Option<Int> keys must match Some(1), got: {:?}",
        rep.outcome
    );
}

#[test]
fn audit2_8_temporal_formula_lexical_scope_and_no_ignored_stmts() {
    let src_scope = r#"
const K: Int = 1;

struct State {
    x: 0..=2,
}

impl State {
    action init() -> State { State { x: 1 } }
    action next(self) -> State { self }
    fn target_is_global() -> Temporal {
        always(fn(s: State) { s.x == K })
    }
    fn wrapped() -> Temporal {
        all K in 0..=2 { State::target_is_global() }
    }
}

model m {
    init = State::init;
    next = State::next;
    properties = [State::wrapped];
    deadlock = false;
}
"#;
    let prog = load(src_scope, "m");
    let rep = engine_check(&prog, &EngineOptions::default());
    assert!(
        matches!(rep.outcome, EngineOutcome::Ok),
        "named Temporal fn must resolve global K (= 1), not caller quantifier binder K: {:?}",
        rep.outcome
    );

    let src_stmt = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn prop() -> Temporal {
        let X = 1;
        eventually(fn(s: State) { s.x == 0 })
    }
}
model m {
    init = State::init;
    next = State::next;
    properties = [State::prop];
    deadlock = false;
}
"#;
    let msg = load_err(src_stmt, "m");
    assert!(
        msg.contains("statement"),
        "statements before temporal formula tail must be rejected, got: {msg}"
    );
}

#[test]
fn audit2_9_empty_set_and_seq_rejected_for_bool_and_int() {
    let req_seq = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { require []; Self { x: 1 } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
    let msg1 = load_err(req_seq, "m");
    assert!(msg1.contains("sequence"), "require [] must fail typecheck: {msg1}");

    let req_set = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { require {}; Self { x: 1 } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
    let msg2 = load_err(req_set, "m");
    assert!(msg2.contains("set"), "require {{}} must fail typecheck: {msg2}");

    let seq_as_int = r#"
struct State { x: Int }
impl State {
    action init() -> State { let v: Int = []; State { x: v } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
    let msg3 = load_err(seq_as_int, "m");
    assert!(msg3.contains("sequence"), "let v: Int = [] must fail typecheck: {msg3}");
}

#[test]
fn audit2_10_qualified_ctor_does_not_resolve_to_local_variant() {
    let dir = std::env::temp_dir().join(format!("spock_audit2_10_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    std::fs::write(dir.join("lib.spock"), "type Status = Online | Offline;\n").unwrap();
    let main_src = r#"
use lib;

type Here = Red | Blue;

struct State {
    h: Here,
}

impl State {
    action init() -> State {
        State { h: lib::Red }
    }
    action next(self) -> State { self }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let main_path = dir.join("main.spock");
    std::fs::write(&main_path, main_src).unwrap();
    let errs = spock_types::load_all(main_path.to_str().unwrap(), main_src, Some("m"))
        .expect_err("lib::Red must NOT resolve to local Here::Red");
    let _ = std::fs::remove_dir_all(&dir);
    let msg = errs.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n");
    assert!(msg.contains("lib::Red"), "expected unknown lib::Red diagnostic, got: {msg}");
}

#[test]
fn audit3_1_seq_map_filter_flat_map_builder_matches_vm_and_jit() {
    let elems = (0..4096).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let src = format!(
        r#"
struct State {{
    mapped_len: Int,
    filtered_len: Int,
    flat_len: Int,
    sample_ok: Bool,
}}

impl State {{
    action init() -> State {{
        let xs = [{elems}];
        let mapped = xs.map(fn(x: Int) {{ x + 1 }});
        let filtered = xs.filter(fn(x: Int) {{ x % 2 == 0 }});
        let flat = filtered.slice(0, 64).flat_map(fn(x: Int) {{ [x, x + 1] }});
        State {{
            mapped_len: mapped.len(),
            filtered_len: filtered.len(),
            flat_len: flat.len(),
            sample_ok: mapped[0] == 1 && mapped[4095] == 4096 && filtered[10] == 20 && flat[3] == 3,
        }}
    }}
    action next(self) -> State {{ self }}
    fn inv(self) -> Bool {{
        self.mapped_len == 4096
            && self.filtered_len == 2048
            && self.flat_len == 128
            && self.sample_ok
    }}
}}

model m {{
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}}
"#
    );
    let prog = load(&src, "m");
    let vm = spock_engine::check_on(&prog, &EngineOptions::default(), spock_engine::Backend::Vm);
    assert!(matches!(vm.outcome, EngineOutcome::Ok), "VM seq HOF builder failed: {:?}", vm.outcome);
    let jit = spock_engine::check_on(
        &prog,
        &EngineOptions::default(),
        spock_engine::Backend::MachineCode,
    );
    assert!(
        matches!(jit.outcome, EngineOutcome::Ok),
        "MachineCode JIT seq HOF builder failed: {:?}",
        jit.outcome
    );
}

#[test]
fn audit3_2_max_distinct_cuts_off_large_initial_space_early() {
    let src = r#"
struct State {
    a: 0..=99,
    b: 0..=99,
}

impl State {
    action init() -> State {
        any x in 0..=99 {
            any y in 0..=99 {
                State { a: x, b: y }
            }
        }
    }
    action pair() -> State { any x in 0..=1 { State { a: x, b: 0 } } }
    action expand(self) -> State { State::init() }
    fn not_last(self) -> Bool { self.a != 99 || self.b != 99 }
    action next(self) -> State { self }
    fn inv(self) -> Bool { true }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
model pair { ..m; init = State::pair; next = State::expand; }
model late { ..m; invariants = [State::not_last]; }
"#;
    let prog = load(src, "m");
    let pair = load(src, "pair");
    let late = load(src, "late");
    for workers in [1, 4] {
        let options = EngineOptions { workers, max_distinct: Some(1), ..EngineOptions::exact() };
        // RFD0004 checks the budget after the complete initial frontier. No
        // successor may be generated, even if it would be a duplicate.
        for (program, roots) in [(&prog, 10_000), (&pair, 2)] {
            let rep = engine_check(program, &options);
            assert!(
                matches!(&rep.outcome, EngineOutcome::Error { kind: ErrorKind::Budget, message, .. }
                    if message.contains("limit 1")),
                "expected max-distinct limit 1 stop, got: {:?}",
                rep.outcome
            );
            assert_eq!((rep.distinct, rep.generated, rep.depth), (roots, roots, 1));
        }
        // At exactly the limit, the two roots may expand the large next level.
        let expanded = engine_check(&pair, &EngineOptions { max_distinct: Some(2), ..options });
        assert!(matches!(expanded.outcome, EngineOutcome::Error { kind: ErrorKind::Budget, .. }));
        assert_eq!((expanded.distinct, expanded.depth), (10_000, 2));

        // The budget cannot hide a violation on the last initial state.
        let rep = engine_check(&late, &options);
        let EngineOutcome::InvariantViolated { trace, .. } = rep.outcome else {
            panic!("expected initial violation, got {:?}", rep.outcome);
        };
        assert_eq!(trace.len(), 1);
        assert_eq!(trace[0].fields, [99, 99].map(spock_ir::Value::Int));
    }
}

#[test]
fn tuple_setof_membership_checks_all_inner_binder_domains() {
    // Bijective tuple-projection membership (`x in { (a, b) for a in D1, b in D2 }`) with no
    // filter previously skipped `emit_setof_all_elem_checks` unless a domain was literally a
    // `SetOf`. Any fault in `D2` (or `D3`, ...) was dropped when `x.0` missed `D1` or hit a
    // non-faulting `a` in `D1`.
    let failing_cases: &[(&str, &str)] = &[
        (
            "div0_miss",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { !((99, 0) in { (a, b) for a in {1}, b in { 1 / 0 } }) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "dependent_other_elem",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 2 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { (self.x, 1) in { (a, b) for a in {1, 2}, b in { 1 / (a - 1) } } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "empty_set_min",
            r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {} } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { !((99, 0) in { (a, b) for a in {1}, b in { self.s.min() } }) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "empty_set_max",
            r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {} } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { !((99, 0) in { (a, b) for a in {1}, b in { self.s.max() } }) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "missing_map_key",
            r#"
struct State { m: Map<Int, Set<Int>> }
impl State {
    action init() -> State { State { m: { 2 -> {10} } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { (2, 10) in { (a, b) for a in {1, 2}, b in self.m[a] } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "empty_seq_head",
            r#"
struct State { xs: Seq<Int> }
impl State {
    action init() -> State { State { xs: [] } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { !((99, 0) in { (a, b) for a in {1}, b in { self.xs.head() } }) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "dup_map_keys",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((99, 0) in { (a, b) for a in {1}, b in ({ a -> 10, 1 -> 20 }).keys() })
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "i64_overflow",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((99, 0) in { (a, b) for a in {1}, b in { 9223372036854775807 + a } })
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "triple_binder_div0",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((99, 99, 0) in { (a, b, c) for a in {1}, b in {2}, c in { 1 / 0 } })
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "type_outer_binder_div0",
            r#"
type K = 1..=2;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((99, 0) in { (a, b) for a: K, b in { 1 / (a - 1) } })
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "next_guard_div0",
            r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require !((99, 0) in { (a, b) for a in {1}, b in { 1 / 0 } });
        self
    }
    fn ok(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
    ];

    for (name, src) in failing_cases {
        let prog = load(src, "m");
        let eng = engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() });
        assert!(
            matches!(eng.outcome, EngineOutcome::Error { .. }),
            "{name}: engine must error, got {:?}",
            eng.outcome
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "{name}: prove must fail well-definedness, got {:?}",
            pr.outcome
        );
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "{name}: check_symbolic must error, got {:?}",
            sym.outcome
        );
    }

    // Constant evaluation with a faulting bijective tuple comprehension must also fail.
    let const_src = r#"
const BAD: Bool = !((99, 0) in { (a, b) for a in {1}, b in { 1 / 0 } });
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { BAD }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let const_prog = load(const_src, "m");
    assert!(matches!(
        engine_check(&const_prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
            .outcome,
        EngineOutcome::Error { .. }
    ));
    let const_pr = prove(&const_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
    assert!(
        !matches!(const_pr.outcome, ProveOutcome::Proved),
        "const_div0 must not prove: {:?}",
        const_pr.outcome
    );

    // Parameterized (`--vary P` and `--vary N`) controls must fail too.
    let vary_p_src = r#"
type P;
struct State { m: Map<P, Set<P>>, p0: P }
impl State {
    action init() -> State {
        any p: P { State { m: { p -> {p} }, p0: p } }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        (self.p0, self.p0) in { (a, b) for a: P, b in self.m[a] }
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let vary_p_prog = load_abstract(vary_p_src, "m");
    let vary_p_pr =
        prove(&vary_p_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
    assert!(
        matches!(vary_p_pr.outcome, ProveOutcome::Failed { .. }),
        "vary P tuple SetOf missing map key must fail, got {:?}",
        vary_p_pr.outcome
    );

    let vary_n_src = r#"
const N: Nat;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((-1, 0) in { (a, b) for a in (1..=N), b in { 1 / (a - 1) } })
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let vary_n_prog = load_abstract(vary_n_src, "m");
    let vary_n_pr =
        prove(&vary_n_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
    assert!(
        matches!(vary_n_pr.outcome, ProveOutcome::Failed { .. }),
        "vary N tuple SetOf div0 must fail, got {:?}",
        vary_n_pr.outcome
    );

    // Positive controls: an empty outer domain never evaluates the inner domain, and a safe
    // multi-binder tuple comprehension still proves cleanly.
    let ok_src = r#"
struct State { empty: Set<Int> }
impl State {
    action init() -> State { State { empty: {} } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        !((99, 0) in { (a, b) for a in self.empty, b in { 1 / 0 } })
            && (2, 1) in { (a, b) for a in {2, 3}, b in { 1 / (a - 1) } }
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let ok_prog = load(ok_src, "m");
    assert_eq!(
        engine_check(&ok_prog, &EngineOptions { workers: 1, ..EngineOptions::default() }).outcome,
        EngineOutcome::Ok
    );
    assert_eq!(
        prove(&ok_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
        ProveOutcome::Proved
    );
}

fn prove_rejected_soundly(outcome: &ProveOutcome) -> bool {
    match outcome {
        ProveOutcome::Failed { .. } => true,
        ProveOutcome::Error { message, .. } => message.contains("not supported in SMT"),
        _ => false,
    }
}

#[test]
fn range_set_and_len_overflow_checks_i64_bounds() {
    // Materialized ranges and arithmetic `.len()` shortcuts (`RangeSet`, `RangeSetExcl`,
    // `Set` union delta, `Map` update delta, `MapOf` over a range, and `try_encode_len_zero_cmp`)
    // must check that their cardinality fits in signed 64-bit `Int` (`i64`).
    let failing_cases: &[(&str, &str)] = &[
        ("incl_len_gt_zero", "(-1..=9223372036854775807).len() > 0"),
        ("incl_len_gt_i64max", "(-1..=9223372036854775807).len() > 9223372036854775807"),
        ("excl_len_gt_zero", "(-9223372036854775808..1).len() > 0"),
        (
            "union_delta_i64max_plus1",
            "((0..=9223372036854775806) | { -1 }).len() > 9223372036854775807",
        ),
        (
            "map_update_delta_i64max_plus1",
            "({ k -> 0 for k in (0..=9223372036854775806) }).update(-1, 0).len() > 9223372036854775807",
        ),
        (
            "diff_from_overflow_range",
            "((-1..=9223372036854775807) - { 0, 1 }).len() == 9223372036854775807",
        ),
        ("mapof_overflow_range_len", "({ k -> 0 for k in (-1..=9223372036854775807) }).len() > 0"),
        ("let_bound_overflow_range_len", "{ let s = -1..=9223372036854775807; s.len() > 0 }"),
        ("overflow_range_is_empty", "!(-1..=9223372036854775807).is_empty()"),
        ("overflow_range_min", "(-1..=9223372036854775807).min() == -1"),
        (
            "overflow_range_inter_len",
            "((-1..=9223372036854775807) & (-1..=9223372036854775807)).len() > 0",
        ),
    ];

    for (name, expr) in failing_cases {
        let src = format!(
            "struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load(&src, "m");
        assert!(
            matches!(
                engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
                    .outcome,
                EngineOutcome::Error { .. }
            ),
            "{name}: engine must error"
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        if matches!(*name, "let_bound_overflow_range_len" | "overflow_range_inter_len") {
            assert!(
                prove_rejected_soundly(&pr.outcome),
                "{name}: prove must reject i64 cardinality overflow, got {:?}",
                pr.outcome
            );
        } else {
            assert!(
                matches!(pr.outcome, ProveOutcome::Failed { .. }),
                "{name}: prove must fail i64 cardinality overflow, got {:?}",
                pr.outcome
            );
        }
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")),
            "{name}: check_symbolic must reject i64 cardinality overflow, got {:?}",
            sym.outcome
        );
    }

    // Parameterized `--vary N` (`N: Nat`, up to `i64::MAX`): `(0..=N).len()` overflows at
    // `N == i64::MAX`, whereas `(1..=N).len()` and `(0..N).len()` stay within `i64`.
    let vary_overflow_src = r#"
const N: Nat;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { (0..=N).len() >= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let vary_overflow_prog = load_abstract(vary_overflow_src, "m");
    let vary_overflow_pr =
        prove(&vary_overflow_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
    assert!(
        matches!(vary_overflow_pr.outcome, ProveOutcome::Failed { .. }),
        "vary N `(0..=N).len()` must fail at N = i64::MAX, got {:?}",
        vary_overflow_pr.outcome
    );

    let vary_ok_src = r#"
const N: Nat;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        (1..=N).len() == N
            && (0..N).len() == N
            && 0 in (-1..=9223372036854775807)
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let vary_ok_prog = load_abstract(vary_ok_src, "m");
    assert_eq!(
        prove(&vary_ok_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
        ProveOutcome::Proved
    );
}

#[test]
fn range_materialization_and_domain_type_overflow_controls() {
    // 1. Every non-bare-membership consumer of `RangeSet` / `RangeSetExcl` (`MapOf`, `in` over
    // `|`/`&`/`-`, `SetOf`, `Quant`, `Choose`, `Step::OneOf`) materializes the range and must
    // fail `i64` cardinality checks rather than silently dropping them in `set_member`.
    let materialized_fail_cases: &[(&str, &str)] = &[
        ("mapof_index", "({ k -> 0 for k in (-1..=9223372036854775807) })[0] == 0"),
        ("mapof_contains_key", "({ k -> 0 for k in (-1..=9223372036854775807) }).contains_key(0)"),
        ("mapof_keys_len", "({ k -> 0 for k in (-1..=9223372036854775807) }).keys().len() > 0"),
        ("mapof_in_keys", "0 in ({ k -> 0 for k in (-1..=9223372036854775807) }).keys()"),
        ("mapof_excl_index", "({ k -> 0 for k in (-9223372036854775808..1) })[0] == 0"),
        ("in_union_range", "0 in ((-1..=9223372036854775807) | { 0 })"),
        ("in_inter_range", "0 in ((-1..=9223372036854775807) & { 0 })"),
        ("in_diff_range", "0 in ((-1..=9223372036854775807) - { 1 })"),
        ("in_setof_id_range", "0 in { a for a in (-1..=9223372036854775807) }"),
        ("in_setof_union_range", "0 in { a for a in ((-1..=9223372036854775807) | { 0 }) }"),
        ("in_setof_filtered_range", "0 in { x for x in (-1..=9223372036854775807) if x == 0 }"),
        (
            "in_setof_tuple_range",
            "(0, 0) in { (a, b) for a in (-1..=9223372036854775807), b in { 0 } }",
        ),
        ("quant_exists_range", "exists x in (-1..=9223372036854775807) { x == -1 }"),
        ("choose_range", "(choose x in (-1..=9223372036854775807) { x == 0 }) == 0"),
    ];

    for (name, expr) in materialized_fail_cases {
        let src = format!(
            "struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load(&src, "m");
        assert!(
            matches!(
                engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
                    .outcome,
                EngineOutcome::Error { .. }
            ),
            "{name}: engine must error"
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        if *name == "mapof_keys_len" {
            assert!(
                prove_rejected_soundly(&pr.outcome),
                "{name}: prove must reject materialized overflowing range, got {:?}",
                pr.outcome
            );
        } else {
            assert!(
                matches!(pr.outcome, ProveOutcome::Failed { .. }),
                "{name}: prove must fail materialized overflowing range, got {:?}",
                pr.outcome
            );
        }
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")),
            "{name}: check_symbolic must reject materialized overflowing range, got {:?}",
            sym.outcome
        );
    }

    // `Step::OneOf` over an overflowing range must also be rejected.
    let oneof_range_src = r#"
struct State { x: Int }
impl State {
    action init() -> State { any v in (-1..=9223372036854775807) { State { x: v } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x >= -1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let oneof_prog = load(oneof_range_src, "m");
    assert!(matches!(
        engine_check(&oneof_prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
            .outcome,
        EngineOutcome::Error { .. }
    ));
    assert!(matches!(
        prove(&oneof_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
        ProveOutcome::Failed { .. }
    ));
    assert!(matches!(
        check_symbolic(&oneof_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Error { .. }
    ));

    // 2. Wrapping an `i64::MAX + 1` collection in `let`, non-literal `|`, `if`, `.keys()`,
    // filtered `SetOf`, helper parameters, state fields, or product `SetOf` must never bypass
    // `i64` cardinality overflow checks via `try_encode_len_zero_cmp`.
    let len_bypass_cases: &[(&str, &str)] = &[
        (
            "setof_filtered_range_len",
            "({ x for x in (-1..=9223372036854775807) if x == 0 }).len() > 0",
        ),
        ("let_union_len_gt0", "{ let s = (0..=9223372036854775806) | { -1 }; s.len() > 0 }"),
        ("let_union_is_empty", "{ let s = (0..=9223372036854775806) | { -1 }; !s.is_empty() }"),
        ("let_union_swapped_lt", "{ let s = (0..=9223372036854775806) | { -1 }; 0 < s.len() }"),
        ("let_base_then_union", "{ let s = 0..=9223372036854775806; (s | { -1 }).len() > 0 }"),
        (
            "let_map_update_len_gt0",
            "{ let m = ({ k -> 0 for k in (0..=9223372036854775806) }).update(-1, 0); m.len() > 0 }",
        ),
        ("nonlit_union_range", "((0..=9223372036854775806) | (-1..=-1)).len() > 0"),
        (
            "if_wrapped_union",
            "(if true { (0..=9223372036854775806) | { -1 } } else { {} }).len() > 0",
        ),
        (
            "map_update_keys_len",
            "({ k -> 0 for k in (0..=9223372036854775806) }).update(-1, 0).keys().len() > 0",
        ),
        (
            "setof_over_union_len",
            "({ x for x in ((0..=9223372036854775806) | { -1 }) if true }).len() > 0",
        ),
        (
            "product_setof_overflow_len",
            "({ (a, b) for a in (0..=4000000000), b in (0..=4000000000) }).len() > 0",
        ),
    ];

    for (name, expr) in len_bypass_cases {
        let src = format!(
            "struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load(&src, "m");
        assert!(
            matches!(
                engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
                    .outcome,
                EngineOutcome::Error { .. }
            ),
            "{name}: engine must error"
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(
            prove_rejected_soundly(&pr.outcome),
            "{name}: prove must reject overflowing .len() (not Z3 missing), got {:?}",
            pr.outcome
        );
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")),
            "{name}: check_symbolic must reject overflowing .len(), got {:?}",
            sym.outcome
        );
    }

    // Helper parameter and state field wrappers over `i64::MAX + 1` sets.
    let helper_src = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn nonempty(s: Set<Int>) -> Bool { s.len() > 0 }
    fn ok(self) -> Bool { State::nonempty((0..=9223372036854775806) | { -1 }) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let helper_prog = load(helper_src, "m");
    assert!(matches!(
        engine_check(&helper_prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
            .outcome,
        EngineOutcome::Error { .. }
    ));
    assert!(prove_rejected_soundly(
        &prove(&helper_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome
    ));
    assert!(matches!(
        check_symbolic(&helper_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")
    ));

    let state_field_src = r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: (0..=9223372036854775806) | { -1 } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.s.len() > 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let state_field_prog = load(state_field_src, "m");
    assert!(matches!(
        engine_check(&state_field_prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
            .outcome,
        EngineOutcome::Error { .. }
    ));
    assert!(prove_rejected_soundly(
        &prove(&state_field_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() })
            .outcome
    ));
    assert!(matches!(
        check_symbolic(
            &state_field_prog,
            &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }
        )
        .outcome,
        SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")
    ));

    // 3. `Domain::Type` over a `Range` type with `> i64::MAX` elements must check cardinality
    // in `SetOf`, `MapOf`, `Quant`, `Choose`, and `Step::OneOf`.
    let domain_type_cases: &[(&str, &str)] = &[
        ("big_type_setof_len", "({ x for x: Big }).len() > 0"),
        ("big_type_mapof_len", "({ k -> 0 for k: Big }).len() > 0"),
        ("big_type_mapof_index", "({ k -> 0 for k: Big })[0] == 0"),
        ("big_type_setof_in", "0 in { x for x: Big }"),
        ("big_type_quant", "exists x: Big { x == 0 }"),
        ("big_type_choose", "(choose x: Big { x == 0 }) == 0"),
        ("big_type_inner_tuple", "!((99, 0) in { (a, b) for a in { 1 }, b: Big })"),
    ];

    for (name, expr) in domain_type_cases {
        let src = format!(
            "type Big = -1..=9223372036854775807;\n\
             struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load(&src, "m");
        assert!(
            matches!(
                engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
                    .outcome,
                EngineOutcome::Error { .. }
            ),
            "{name}: engine must error"
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "{name}: prove must fail on overflowing Domain::Type range, got {:?}",
            pr.outcome
        );
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "{name}: check_symbolic must error on overflowing Domain::Type range, got {:?}",
            sym.outcome
        );
    }

    // 4. `--vary N` controls (`N: Nat` up to `i64::MAX`) that overflow `i64` at `N == i64::MAX`.
    let vary_fail_cases: &[(&str, &str)] = &[
        ("vary_mapof_0_to_n", "({ k -> 0 for k in (0..=N) })[0] == 0"),
        ("vary_setof_0_to_n_len", "({ x for x in (0..=N) if x == 0 }).len() >= 1"),
        ("vary_let_1_to_n_union_0_len", "{ let s = (1..=N) | { 0 }; s.len() > 0 }"),
    ];

    for (name, expr) in vary_fail_cases {
        let src = format!(
            "const N: Nat;\n\
             struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load_abstract(&src, "m");
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        if *name == "vary_mapof_0_to_n" {
            assert!(
                matches!(pr.outcome, ProveOutcome::Failed { .. }),
                "{name}: --vary N must fail at N = i64::MAX, got {:?}",
                pr.outcome
            );
        } else {
            assert!(
                prove_rejected_soundly(&pr.outcome),
                "{name}: --vary N must reject at N = i64::MAX, got {:?}",
                pr.outcome
            );
        }
    }

    // 5. Positive controls: bare `in` on an overflowing range, `1..=N` and `0..N` in `MapOf`,
    // `SetOf`, `Quant`, and `Set<1..=N>` / `Set<Node>` `.is_empty()` continue to prove cleanly.
    let vary_positive_src = r#"
const N: Nat;
type Node;
type Id = 1..=N;
struct State { ids: Set<Id>, nodes: Set<Node> }
impl State {
    action init() -> State { State { ids: {}, nodes: {} } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        0 in (-1..=9223372036854775807)
            && self.ids.is_empty()
            && self.nodes.is_empty()
            && (1..=N).len() == N
            && (0..N).len() == N
            && ({ k -> 0 for k in (1..=N) }).len() == N
            && ({ k -> 0 for k: Id }).len() == N
            && ({ x for x: Id }).len() == N
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let vary_pos_prog = load_abstract(vary_positive_src, "m");
    assert_eq!(
        prove(&vary_pos_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
        ProveOutcome::Proved
    );
}

#[test]
fn compound_domain_type_overflow_and_is_empty_regression_controls() {
    // 1. Failing controls: compound `Domain::Type` exceeding `i64::MAX` (`Set<0..=62>`,
    // `Set<B6>`, `HugeBool`, `Map<0..=39, Bool>`, 7-tuples and 7-field structs of `0..=1023`)
    // must fail `prove` and `check_symbolic` rather than falsely proving.
    let compound_decls = r#"
type S63 = Set<0..=62>;
type B6 = (Bool, Bool, Bool, Bool, Bool, Bool);
type S64 = Set<B6>;
type B10 = (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool);
type HugeBool = (B10, B10, B10, B10, B10, B10, Bool, Bool, Bool);
type M40 = Map<0..=39, Bool>;
type Small = 0..=1023;
type Huge = (Small, Small, Small, Small, Small, Small, Small);
struct HugeStruct { a: Small, b: Small, c: Small, d: Small, e: Small, f: Small, g: Small }
"#;
    let compound_fail_cases: &[(&str, &str)] = &[
        ("s63_setof_len", "({ x for x: S63 }).len() > 0"),
        ("s63_mapof_index", "({ k -> 0 for k: S63 })[{}] == 0"),
        ("s63_in_setof", "{} in { x for x: S63 }"),
        ("s63_quant", "exists x: S63 { x == {} }"),
        ("s64_setof_len", "({ x for x: S64 }).len() > 0"),
        ("s64_mapof_index", "({ k -> 0 for k: S64 })[{}] == 0"),
        ("s64_in_setof", "{} in { x for x: S64 }"),
        ("s64_quant", "exists x: S64 { x == {} }"),
        ("huge_bool_setof_len", "({ x for x: HugeBool }).len() > 0"),
        ("huge_bool_mapof_len", "({ k -> 0 for k: HugeBool }).len() > 0"),
        ("huge_bool_quant", "exists x: HugeBool { x.6 }"),
        ("m40_setof_len", "({ x for x: M40 }).len() > 0"),
        ("m40_mapof_index", "({ k -> 0 for k: M40 })[{}] == 0"),
        ("m40_quant", "exists x: M40 { x == {} }"),
        ("huge_tuple_setof_len", "({ x for x: Huge }).len() > 0"),
        ("huge_tuple_mapof_len", "({ k -> 0 for k: Huge }).len() > 0"),
        ("huge_tuple_mapof_index", "({ k -> 0 for k: Huge })[(0, 0, 0, 0, 0, 0, 0)] == 0"),
        ("huge_tuple_in_setof", "(0, 0, 0, 0, 0, 0, 0) in { x for x: Huge }"),
        ("huge_tuple_quant", "exists x: Huge { x.0 == 0 }"),
        ("huge_struct_setof_len", "({ x for x: HugeStruct }).len() > 0"),
        ("huge_struct_quant", "exists x: HugeStruct { x.a == 0 }"),
        (
            "huge_bool_inner_tuple",
            "!((99, ((false, false, false, false, false, false, false, false, false, false), (false, false, false, false, false, false, false, false, false, false), (false, false, false, false, false, false, false, false, false, false), (false, false, false, false, false, false, false, false, false, false), (false, false, false, false, false, false, false, false, false, false), (false, false, false, false, false, false, false, false, false, false), false, false, false)) in { (a, b) for a in { 1 }, b: HugeBool })",
        ),
    ];

    for (name, expr) in compound_fail_cases {
        let src = format!(
            "{compound_decls}\n\
             struct State {{ x: Int }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ x: 0 }} }}\n\
                 action next(self) -> State {{ self }}\n\
                 fn ok(self) -> Bool {{ {expr} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}\n"
        );
        let prog = load(&src, "m");
        assert!(
            matches!(
                engine_check(&prog, &EngineOptions { workers: 1, ..EngineOptions::default() })
                    .outcome,
                EngineOutcome::Error { .. }
            ),
            "{name}: engine must error"
        );
        let pr = prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "{name}: prove must fail on compound Domain::Type exceeding i64::MAX, got {:?}",
            pr.outcome
        );
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { ref message, .. } if !message.contains("z3")),
            "{name}: check_symbolic must error on compound Domain::Type exceeding i64::MAX, got {:?}",
            sym.outcome
        );
    }

    // Symbolic product type `(1..=N, 1..=N)` can exceed `i64::MAX` at `N >= 4_000_000_000`.
    let vary_pair_src = r#"
const N: Nat;
fn pos() -> Bool { N >= 1 }
type Id = 1..=N;
type Pair = (Id, Id);
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { ({ p for p: Pair }).len() > 0 }
}
model m {
    init = State::init;
    next = State::next;
    assumptions = [pos];
    invariants = [State::ok];
    deadlock = false;
}
"#;
    let vary_pair_prog = load_abstract(vary_pair_src, "m");
    assert!(prove_rejected_soundly(
        &prove(&vary_pair_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() })
            .outcome
    ));

    // 2. Positive regression controls: valid models using `.is_empty()` or `.len() == 0 / 1`
    // alongside ranges, `Subsets`, or 2-binder `SetOf` must continue to prove and check cleanly.
    // A finite compound type, an intermediate received-message map, and
    // nested mailboxes whose integer ids are copied from the input graph.
    for (spec, name) in
        [("paxos", "three_ballots"), ("bcast_folklore", "four"), ("yo_yo", "five_nodes")]
    {
        let path = format!("{}/../../specs/{spec}.spock", env!("CARGO_MANIFEST_DIR"));
        let src = std::fs::read_to_string(&path).unwrap();
        let prog = spock_types::load_all(&path, &src, Some(name)).unwrap();
        let sym = check_symbolic(&prog, &SymbolicOptions { depth: 1, ..Default::default() });
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "{spec}::{name}");
    }

    let msg_with_ballot_src = r#"
type Acceptor;
type Value;
const MAX_BALLOT: Int;
type Ballot = 0..=MAX_BALLOT;
struct Msg { acc: Acceptor, bal: Ballot, val: Value }
struct State { msgs: Set<Msg> }
impl State {
    action init() -> State { State { msgs: {} } }
    action next(self) -> State {
        any a: Acceptor, b: Ballot, v: Value {
            require all c in 0..b { c >= 0 };
            if self.msgs.is_empty() {
                State { msgs: self.msgs | { Msg { acc: a, bal: b, val: v } } }
            } else { self }
        }
    }
    fn ok(self) -> Bool { self.msgs.is_empty() || exists m in self.msgs { m.bal >= 0 } }
}
model m {
    type Acceptor = {a1, a2, a3};
    type Value = {v1, v2, v3};
    const MAX_BALLOT = 10;
    init = State::init; next = State::next; invariants = [State::ok]; deadlock = false;
}
"#;
    let msg_prog = load(msg_with_ballot_src, "m");
    assert_eq!(
        prove(&msg_prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
        ProveOutcome::Proved
    );
    assert_eq!(
        check_symbolic(&msg_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Ok
    );

    let positive_abstract_cases: &[(&str, &str)] = &[
        (
            "vary_set_int_len_eq_1_with_2binder_setof",
            r#"
type Client;
struct State { nums: Set<Int>, pairs: Set<(Client, Client)> }
impl State {
    action init() -> State {
        State { nums: { 42 }, pairs: { (a, b) for a: Client, b: Client } }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.nums.len() == 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "vary_set_set_node_is_empty_with_subsets",
            r#"
type Node;
struct State { quorums: Set<Set<Node>> }
impl State {
    action init() -> State { State { quorums: {} } }
    action next(self) -> State {
        any q in ({ n for n: Node }).subsets() {
            if self.quorums.is_empty() { State { quorums: self.quorums | { q } } } else { self }
        }
    }
    fn ok(self) -> Bool { self.quorums.is_empty() || exists q in self.quorums { q <= { n for n: Node } } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "vary_n_set_int_is_empty",
            r#"
const N: Nat;
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {} } }
    action next(self) -> State {
        any i in 1..=N { State { s: self.s | { i } } }
    }
    fn ok(self) -> Bool { self.s.is_empty() || exists x in self.s { x >= 1 } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "vary_n_map_int_is_empty",
            r#"
const N: Nat;
struct State { m: Map<Int, Bool> }
impl State {
    action init() -> State { State { m: {} } }
    action next(self) -> State {
        any i in 1..=N { State { m: self.m.update(i, true) } }
    }
    fn ok(self) -> Bool { self.m.is_empty() || all k in self.m.keys() { self.m[k] } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "vary_n_set_nat_is_empty",
            r#"
const N: Nat;
struct State { s: Set<Nat> }
impl State {
    action init() -> State { State { s: {} } }
    action next(self) -> State {
        any i in 1..=N { State { s: self.s | { i } } }
    }
    fn ok(self) -> Bool { self.s.is_empty() || exists x in self.s { x >= 0 } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
        ),
        (
            "vary_n_set_0_to_n_is_empty_with_range_use",
            r#"
const N: Nat;
type Ticket = 0..=N;
fn bounded() -> Bool { N <= 100 }
struct State { tickets: Set<Ticket> }
impl State {
    action init() -> State { State { tickets: {} } }
    action next(self) -> State {
        any t in 0..=N { State { tickets: self.tickets | { t } } }
    }
    fn ok(self) -> Bool { self.tickets.is_empty() || exists t in self.tickets { t <= N } }
}
model m {
    init = State::init;
    next = State::next;
    assumptions = [bounded];
    invariants = [State::ok];
    deadlock = false;
}
"#,
        ),
    ];

    for (name, src) in positive_abstract_cases {
        let prog = load_abstract(src, "m");
        assert_eq!(
            prove(&prog, &ProveOptions { no_cache: true, ..ProveOptions::default() }).outcome,
            ProveOutcome::Proved,
            "{name}: valid abstract model must prove cleanly"
        );
    }
}

#[test]
fn checked_domains_survive_body_and_length_optimizations() {
    let mut missed = Vec::new();
    let mut reject = |name: &str, src: &str, varying: bool| {
        let p = if varying { load_abstract(src, "m") } else { load(src, "m") };
        if !varying {
            assert!(
                matches!(
                    engine_check(&p, &EngineOptions { workers: 1, ..Default::default() }).outcome,
                    EngineOutcome::Error { .. }
                ),
                "{name}"
            );
        }
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        if !prove_rejected_soundly(&pr)
            || !matches!(&sym,SymbolicOutcome::Error{message,..} if !message.contains("z3"))
        {
            missed.push(format!("{name}: {pr:?} {sym:?}"));
        }
    };
    let model = |decl: &str, expr: &str, assumptions: &str| {
        format!(
            r#"
        {decl}
        struct State {{ x: Int }}
        impl State {{
            action init() -> State {{ State {{ x: 0 }} }}
            action next(self) -> State {{ self }}
            fn ok(self) -> Bool {{ {expr} }}
        }}
        model m {{ init = State::init; next = State::next; {assumptions} invariants = [State::ok]; deadlock = false; }}
    "#
        )
    };
    let types = "type Big = -1..=9223372036854775807; type S = Set<0..=62>;
        type B = (Bool,Bool,Bool,Bool,Bool,Bool,Bool,Bool,Bool,Bool);
        type Huge = (B,B,B,B,B,B,Bool,Bool,Bool);";
    for expr in [
        "(choose x in {1} { exists y: Big { y == 0 } }) == 1",
        "(choose x in {1} { exists y: S { y == {} } }) == 1",
        "(choose x in {1} { {} in { y for y: S } }) == 1",
        "(choose x in {1} { ({ k -> 0 for k: S }).contains_key({}) }) == 1",
        "(choose x in 0..=100 { exists y: Big { y == 0 } }) == 0",
        "(choose x in 0..=100 { exists y: Huge { y.6 } }) == 0",
    ] {
        reject(expr, &model(types, expr, ""), false);
    }
    for (decl, expr) in [
        (
            "fn hi(x: Small) -> Set<Int> { 0..=x } fn lo(x: Small) -> Set<Int> { x..=-1 }",
            "(hi(5000000000000000000) | lo(-5000000000000000000)).len() > 0",
        ),
        ("fn pow(x: Small) -> Bool { (0..=x).subsets().len() > 0 }", "pow(62)"),
        (
            "fn prod(x: Small) -> Bool { ({ (a,b) for a in 0..=x, b in 0..=x }).len() > 0 }",
            "prod(4000000000)",
        ),
    ] {
        reject(expr, &model(&format!("type Small = 0..=10; {decl}"), expr, ""), false);
    }
    let wide = "((0..=5000000000000000000) | (-5000000000000000000..=-1))";
    let tautology = "s.len() == 0 || s.len() > 0";
    for expr in [
        format!("all s in {wide}.subsets() {{ {tautology} }}"),
        format!("all m in maps({wide}, {{true}}) {{ m.len() > 0 }}"),
    ] {
        reject(&expr, &model("", &expr, ""), false);
    }
    let split = r#"
        any a in (0..=5000000000000000000).subsets() {
            any b in (-5000000000000000000..=-1).subsets() { State { s: a | b } }
        }
    "#;
    for (ty, init) in [
        ("Set<Int>", format!("any s in {wide}.subsets() {{ State {{ s }} }}")),
        ("Map<Int,Bool>", format!("any s in maps({wide}, {{true}}) {{ State {{ s }} }}")),
        ("Set<Int>", split.to_owned()),
    ] {
        let src = format!(
            r#"
            struct State {{ s: {ty} }}
            impl State {{
                action init() -> State {{ {init} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.s.len() == 0 || self.s.len() > 0 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        reject(&init, &src, false);
    }
    for (body, assumes) in [
        ("((0..=N).subsets()).len() > 0 && N <= 10", "a"),
        ("((0..=N).subsets()).len() > 0", "a,b"),
        ("({ (x,y) for x in 1..=N, y in 1..=N }).len() > 0 && N <= 10", "a"),
    ] {
        reject(
            body,
            &model(
                &format!("const N: Nat; fn a() -> Bool {{ {body} }} fn b() -> Bool {{ N <= 10 }}"),
                "true",
                &format!("assumptions = [{assumes}];"),
            ),
            true,
        );
    }
    for (ty, n, expr) in [
        ("(Id,Id)", 1, "exists p: T { p.0 == 1 }"),
        ("(Id,Id)", 1, "(1,1) in { p for p: T }"),
        ("(Id,Id)", 1, "({ k -> 0 for k: T })[(1,1)] == 0"),
        ("Set<Id>", 63, "exists s: T { s == {} }"),
        ("Map<Id,Bool>", 40, "exists m: T { m == {} }"),
        ("(Id,Id)", 4000000000_i64, "exists p: T { p.0 == 1 }"),
    ] {
        reject(
            expr,
            &model(
                &format!(
                    "const N: Nat; type Id = 1..=N; type T = {ty}; fn big() -> Bool {{ N >= {n} }}"
                ),
                expr,
                "assumptions = [big];",
            ),
            true,
        );
    }
    assert!(missed.is_empty(), "{}", missed.join("\n"));
}

#[test]
fn repeated_insertions_need_a_bound_on_the_whole_reachable_support() {
    // At 3,037,000,500 atoms, the set of pairs can contain more than MAX
    // distinct values. A single insertion per step doesn't bound its length.
    let pairs = r#"
type Node;
struct State { edges: Set<(Node, Node)> }
impl State {
    action init() -> State { State { edges: {} } }
    action next(self) -> State {
        any p in { (a, b) for a: Node, b: Node } {
            State { edges: self.edges | { p } }
        }
    }
    fn ok(self) -> Bool { self.edges.is_empty() || exists p in self.edges { p.0 == p.0 } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let fixed = load(&pairs.replace("model m {", "model m { type Node = {a,b,c};"), "m");
    assert_eq!(
        prove(&fixed, &ProveOptions { no_cache: true, ..Default::default() }).outcome,
        ProveOutcome::Proved
    );
    let mut cases = vec![load_abstract(pairs, "m")];
    for (ty, update) in
        [("Set<Int>", "self.s | {self.c}"), ("Map<Int,Bool>", "self.s.update(self.c,true)")]
    {
        let src = format!(
            r#"
            struct State {{ s: {ty}, c: Int }}
            impl State {{
                action init() -> State {{ State {{ s: {{}}, c: -9223372036854775808 }} }}
                action next(self) -> State {{
                    if self.c < 9223372036854775807 {{
                        State {{ s: {update}, c: self.c + 1 }}
                    }} else {{ self }}
                }}
                fn ok(self) -> Bool {{ self.s.len() == 0 || self.s.len() > 0 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        cases.push(load(&src, "m"));
    }
    let split = r#"
        struct State { s: Set<Int> }
        impl State {
            action init() -> State { State { s: {} } }
            action next(self) -> State {
                any {
                    any i in 0..=5000000000000000000 { State { s: self.s | {i} } },
                    any j in -5000000000000000000..=-1 { State { s: self.s | {j} } }
                }
            }
            fn ok(self) -> Bool { self.s.len() == 0 || self.s.len() > 0 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    cases.push(load(split, "m"));
    for p in cases {
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        assert!(
            matches!(pr, ProveOutcome::Error{ref message,..} if message.contains("not supported in SMT")),
            "{pr:?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        assert!(
            matches!(sym, SymbolicOutcome::Error{ref message,..} if message.contains("not supported in SMT")),
            "{sym:?}"
        );
    }
}

#[test]
fn symbolic_compound_sizes_at_the_last_fitting_exponent() {
    for (domain, n, size) in [
        ("Set<Id>", 62, 1_i64 << 62),
        ("Map<Id,Bool>", 39, 3_i64.pow(39)),
        ("(Id,Id)", 3_037_000_499_i64, 3_037_000_499_i64.pow(2)),
    ] {
        let src = format!(
            r#"
            const N: Nat;
            type Id = 1..=N;
            type T = {domain};
            fn bound() -> Bool {{ N == {n} }}
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{ State {{ x: 0 }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ ({{ x for x: T }}).len() == {size} }}
            }}
            model m {{ init = State::init; next = State::next; assumptions = [bound]; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        let p = load_abstract(&src, "m");
        assert_eq!(
            prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome,
            ProveOutcome::Proved,
            "{domain}"
        );
        assert_eq!(
            check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome,
            SymbolicOutcome::Ok,
            "{domain}"
        );
    }
}

#[test]
fn temporal_binders_contribute_to_collection_length_bounds() {
    let wide = "(0..=5000000000000000000) | (-5000000000000000000..=-1)";
    let singleton = format!("{{ {wide} }}");
    let subsets = format!("({wide}).subsets()");
    let maps = format!("maps({wide}, {{true}})");
    let tautology = "a.len() == 0 || a.len() > 0";
    let always = format!("always(fn(s: State) {{ {tautology} }})");
    let initial = format!("fn(s: State) {{ {tautology} }}");
    let step = format!("always(fn(s: State, t: State) {{ {tautology} }})");
    let mut missed = Vec::new();
    for (domain, body) in [
        (singleton.as_str(), always.as_str()),
        (&subsets, &always),
        (&maps, &always),
        (&singleton, "always(fn(s: State) { !a.is_empty() })"),
        (&singleton, "!eventually(fn(s: State) { a.is_empty() })"),
        (
            "{5000000000000000000}, y in {-5000000000000000000}",
            "always(fn(s: State) { ((1..=a) | (y..=0)).len() > 0 })",
        ),
        (&singleton, &initial),
        (&singleton, &step),
    ] {
        let src = format!(
            r#"
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{ State {{ x: 0 }} }}
                action next(self) -> State {{ State {{ x: 1 }} }}
                fn prop() -> Temporal {{ all a in {domain} {{ {body} }} }}
            }}
            model m {{ init = State::init; next = State::next; properties = [State::prop]; deadlock = false; }}
        "#
        );
        let p = load(&src, "m");
        let engine = engine_check(&p, &EngineOptions { workers: 1, ..Default::default() }).outcome;
        assert!(matches!(engine, EngineOutcome::Error { .. }), "{src}: {engine:?}");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        if !prove_rejected_soundly(&pr)
            || !matches!(&sym, SymbolicOutcome::Error { message, .. } if message.contains("not supported in SMT"))
        {
            missed.push(format!("{domain} {body}: {pr:?} {sym:?}"));
        }
    }
    assert!(missed.is_empty(), "{}", missed.join("\n"));
}

#[test]
fn exact_recursive_counts_preserve_values_eager_errors_and_refusals() {
    let check = |count: &str, value: &str, expected: i64| {
        let source = format!(
            r#"
            type Item;
            const N: Int;
            fn add(x: Int, n: Int) -> Int {{
                if n == 0 {{ 0 }} else {{ x + add(x, n - 1) }}
            }}
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{ State {{ x: 2 }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.x == 2 && add({value}, {count}) == {expected} }}
            }}
            model m {{ type Item = {{a, b, c}}; const N = 3; init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() });
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() });
        (pr.outcome, sym.outcome)
    };
    assert_eq!(check("N", "self.x", 6), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let size = "{ i for i: Item }.len()";
    assert_eq!(check(size, "self.x", 6), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(size, "self.x", 5);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for (count, value) in [("0", "1 / 0"), ("2", "9223372036854775807")] {
        let (pr, sym) = check(count, value, 0);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    for count in ["self.x", "-1", "1000000"] {
        let (pr, sym) = check(count, "0", 0);
        assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn recursive_set_removal_requires_the_chosen_member() {
    let check = |input: &str, remove: &str, expected: i64| {
        let source = format!(
            r#"
            type Item;
            const INPUT: Set<Item>;
            const OTHER: Item;
            fn count(s: Set<Item>) -> Int {{
                if s.is_empty() {{ 0 }} else {{
                    let x = choose i in s {{ true }};
                    1 + count(s - {{{remove}}})
                }}
            }}
            struct State {{ items: Set<Item> }}
            impl State {{
                action init() -> State {{ State {{ items: INPUT }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ count(self.items) == {expected} }}
            }}
            model m {{ type Item = {{a,b,c}}; const INPUT = {input}; const OTHER = a; init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() });
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() });
        (pr.outcome, sym.outcome)
    };
    for (set, size) in [("{}", 0), ("{a,c}", 2), ("{a,b,c}", 3)] {
        assert_eq!(check(set, "x", size), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check("{a,c}", "x", 1);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("{b}", "OTHER", 3);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_range_removal_counts_the_initial_members() {
    for expected in [3, 2] {
        let source = format!(
            r#"
            type Id = 1..=3;
            fn count(s: Set<Id>) -> Int {{
                if s.is_empty() {{ 0 }} else {{
                    let x = choose i in s {{ true }};
                    1 + count(s - {{x}})
                }}
            }}
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{ State {{ x: count(1..=3) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.x == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
        "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        if expected == 3 {
            assert_eq!((pr, sym), (ProveOutcome::Proved, SymbolicOutcome::Ok));
        } else {
            assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
            assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
        }
    }
}

#[test]
fn permutations_remove_the_current_comprehension_member() {
    let check = |remove: &str, candidate: &str| {
        let source = format!(
            r#"
            type Item;
            const X: Item;
            const Y: Item;
            fn orders(s: Set<Item>) -> Set<Seq<Item>> {{
                if s.is_empty() {{ {{[]}} }} else {{
                    {{q.push(x) for x in s, q in orders(s - {{{remove}}})}}
                }}
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: {candidate} in orders({{X,Y}}) }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{
                type Item = {{a,b}};
                const X = a;
                const Y = b;
                init = State::init;
                next = State::next;
                invariants = [State::valid];
                deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome
    };
    assert_eq!(check("x", "[X,Y]"), ProveOutcome::Proved);
    assert!(matches!(check("x", "[X,X]"), ProveOutcome::Failed { .. }));
    assert!(matches!(check("X", "[X,Y]"), ProveOutcome::Error { .. }));
}

#[test]
fn symbolic_record_choice_is_the_first_satisfying_message() {
    let check = |predicate: &str, expected: i64| {
        let source = format!(
            r#"
            struct Msg {{ sender: Int, value: Int }}
            fn first(ms: Set<Msg>) -> Int {{
                (choose m in ms {{ {predicate} }}).value
            }}
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{
                    State {{ x: first({{Msg {{ sender: 1, value: 0 }},
                                       Msg {{ sender: 0, value: 3 }},
                                       Msg {{ sender: 0, value: 2 }}}}) }}
                }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.x == {expected} }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::valid];
                deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    assert_eq!(check("true", 2), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check("m.value > 2", 3), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check("1 / (3 - m.value) == 1", 2), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("true", 0);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for pred in ["false", "1 / (m.value - 2) == 1"] {
        let (pr, sym) = check(pred, 3);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn countdown_keeps_every_length_in_the_action_domain() {
    let check = |domain: &str, invariant: &str| {
        let source = format!(
            r#"
            fn triangle(n: Int) -> Int {{
                if n == 0 {{ 0 }} else {{ n + triangle(n - 1) }}
            }}
            struct State {{ n: Int, total: Int }}
            impl State {{
                action init() -> State {{
                    any n in {domain} {{ State {{ n, total: triangle(n) }} }}
                }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ {invariant} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome
    };
    let correct = "self.total == (if self.n == 0 { 0 } else { if self.n == 1 { 1 } else { 3 } })";
    assert_eq!(check("0..=2", correct), ProveOutcome::Proved);
    for wrong in ["self.total != 0", "self.total != 1", "self.total != 3"] {
        let pr = check("0..=2", wrong);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    }
    for unbounded in ["-1..=2", "0..=17"] {
        let pr = check(unbounded, correct);
        assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    }
}

#[test]
fn filtered_range_counts_preserve_bounds_and_evaluation_errors() {
    let check = |count: &str, expected: i64| {
        let source = format!(
            r#"
            struct State {{ count: Int }}
            impl State {{
                action init() -> State {{ State {{ count: {count} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.count == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let count = "{ i for i in -2..=2 if i != 0 }.len()";
    for (term, expected) in [
        (count, 4),
        ("{ i for i in -2..2 if i != 0 }.len()", 3),
        ("{ i for i in 3..1 if 1 / i == 0 }.len()", 0),
    ] {
        assert_eq!(check(term, expected), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(count, 3);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for term in [
        "{ i for i in 0..2 if 1 / i == 0 }.len()",
        "{ i for i in -1..=9223372036854775807 if false }.len()",
    ] {
        let (pr, sym) = check(term, 0);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn set_recursion_counts_variants_and_payloads_without_narrowing_ranges() {
    let check = |ty: &str, items: &str, expected: i64| {
        let source = format!(
            r#"
            type Item = | Stop | Data({ty});
            fn count(s: Set<Item>) -> Int {{
                if s.is_empty() {{ 0 }} else {{
                    let x = choose i in s {{ true }};
                    1 + count(s - {{x}})
                }}
            }}
            struct State {{ n: Int }}
            impl State {{
                action init() -> State {{ State {{ n: count({items}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.n == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome
    };
    let items = "{Data(true), Stop, Data(false)}";
    assert_eq!(check("Bool", items, 3), ProveOutcome::Proved);
    let wrong = check("Bool", items, 2);
    assert!(matches!(wrong, ProveOutcome::Failed { .. }), "{wrong:?}");
    let unbounded = check("0..=1", "{Stop, Data(0)}", 2);
    assert!(matches!(unbounded, ProveOutcome::Error { .. }), "{unbounded:?}");
}

#[test]
fn sequence_padding_stops_at_the_limit_and_preserves_the_prefix() {
    let check = |next: &str, limit: &str, expected: &str| {
        let source = format!(
            r#"
            type Cell = | Byte(Int) | Blank
            fn extend(s: Seq<Cell>, n: Int) -> Seq<Cell> {{
                if s.len() >= n {{ s }} else {{ extend({next}, n) }}
            }}
            struct State {{ data: Seq<Cell> }}
            impl State {{
                action init() -> State {{ State {{ data: extend([Byte(1)], {limit}) }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.data == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let push = "s.push(Blank)";
    for (n, result) in [("3", "[Byte(1), Blank, Blank]"), ("0", "[Byte(1)]")] {
        assert_eq!(check(push, n, result), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(push, "2", "[Blank, Blank]");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check(push, "1 / 0", "[Byte(1)]");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    for next in ["s", "s.push(Byte(1 / 0))"] {
        let (pr, sym) = check(next, "2", "[Byte(1)]");
        assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn constant_majority_uses_the_checked_length_comparison() {
    let check = |votes: &str| {
        let source = format!(
            r#"
            type Node;
            type Reply = (Node, Node, Node, Node);
            const MAJORITY: Int = {{ n for n: Node }}.len() / 2 + 1;
            const VOTES: Set<Reply>;
            struct State {{ votes: Set<Reply> }}
            impl State {{
                action init() -> State {{ State {{ votes: VOTES }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.votes.len() >= MAJORITY }}
            }}
            model m {{
                type Node = {{a,b,c}};
                const VOTES = {votes};
                init = State::init;
                next = State::next;
                invariants = [State::ok];
                deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    assert_eq!(check("{(a,a,a,a),(a,a,a,b)}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("{(a,a,a,a)}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
}

#[test]
fn sequence_folds_check_later_iterations_as_well_as_the_result() {
    let check = |step: &str, rest: &str, input: &str, expected: i64| {
        let source = format!(
            r#"
            fn accumulate(a: Int, xs: Seq<Int>) -> Int {{
                if xs.is_empty() {{ a }} else {{ accumulate({step}, {rest}) }}
            }}
            struct State {{ total: Int }}
            impl State {{
                action init() -> State {{ State {{ total: accumulate(0, {input}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.total == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let digit = "10 * a + xs.head()";
    let tail = "xs.tail()";
    for (xs, value) in [("[]", 0), ("[1,2,3]", 123)] {
        assert_eq!(check(digit, tail, xs, value), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(digit, tail, "[1,2,3]", 321);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for (step, xs) in
        [("a + 1 / xs.head()", "[1,0]"), ("a + xs.head()", "[9223372036854775807,1,-1]")]
    {
        let (pr, sym) = check(step, tail, xs, 0);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    let (pr, sym) = check(digit, "xs", "[1]", 1);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn sequence_folds_filter_without_losing_repeated_elements() {
    for expected in ["[3,3]", "[3]"] {
        let source = format!(
            r#"
            fn keep(xs: Seq<Int>, omit: Set<Int>) -> Seq<Int> {{
                if xs.is_empty() {{ [] }}
                else if xs.head() in omit {{ keep(xs.tail(), omit) }}
                else {{ [xs.head()] ++ keep(xs.tail(), omit) }}
            }}
            struct State {{ data: Seq<Int> }}
            impl State {{
                action init() -> State {{ State {{ data: keep([3,1,3], {{1}}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.data == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        if expected == "[3,3]" {
            assert_eq!(pr, ProveOutcome::Proved);
        } else {
            assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        }
    }
}

#[test]
fn compound_set_emptiness_still_requires_a_size_bound() {
    let check = |value: &str, assertion: &str| {
        let source = format!(
            r#"
            struct State {{ pending: Set<Seq<Int>> }}
            impl State {{
                action init() -> State {{ State {{ pending: {value} }} }}
                action next(self) -> State {{ State {{ pending: {value} - {{[0]}} }} }}
                fn ok(self) -> Bool {{ {assertion} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let empty = "self.pending.is_empty()";
    assert_eq!(check("{}", empty), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(
        check("{[1]}", "!self.pending.is_empty()"),
        (ProveOutcome::Proved, SymbolicOutcome::Ok)
    );
    let (pr, sym) = check("{[1]}", empty);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // Both ranges individually fit. Their disjoint images have 2^63 members.
    let too_many = "{ [i] for i in 0..=9223372036854775806 } | {[-1]}";
    let (pr, sym) = check(too_many, "!self.pending.is_empty()");
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(!matches!(sym, SymbolicOutcome::Ok), "{sym:?}");
}

#[test]
fn recursive_quantifiers_keep_the_exclusive_limit_and_guarded_faults() {
    let check = |body: &str, assertion: &str| {
        let source = format!(
            r#"
            fn accepts(n: Int) -> Bool {{
                n == 0 || exists j in -1..n {{ {body} }}
            }}
            struct State {{ n: Int, ok: Bool }}
            impl State {{
                action init() -> State {{
                    any n in 0..=3 {{ State {{ n, ok: accepts(n) }} }}
                }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ {assertion} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let body = "j == n - 2 && accepts(j)";
    assert_eq!(
        check(body, "self.ok == (self.n % 2 == 0)"),
        (ProveOutcome::Proved, SymbolicOutcome::Ok)
    );
    let (pr, sym) = check(body, "self.ok");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("j == n - 1 && (1 / j == 0 || accepts(j))", "true");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check("accepts(n)", "self.ok");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_unions_stop_only_after_all_possible_additions() {
    let check = |step: &str, expected: &str| {
        let source = format!(
            r#"
            type Item;
            const A: Item;
            const B: Item;
            const C: Item;
            const EXPECTED: Set<Item>;
            fn grow(s: Set<Item>) -> Set<Item> {{
                let next = s | {{{step}}};
                if next == s {{ s }} else {{ grow(next) }}
            }}
            struct State {{ found: Set<Item> }}
            impl State {{
                action init() -> State {{ State {{ found: grow({{}}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.found == EXPECTED }}
            }}
            model m {{
                type Item = {{a,b,c}};
                const A = a;
                const B = b;
                const C = c;
                const EXPECTED = {expected};
                init = State::init; next = State::next; invariants = [State::ok]; deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let step = "if B in s { C } else if A in s { B } else { A }";
    assert_eq!(check(step, "{a,b,c}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check("B", "{b}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(step, "{a,b}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // Even the final, stable union must be evaluated.
    let fault = format!("if C in s && 1 / 0 == 0 {{ A }} else {{ {step} }}");
    let (pr, sym) = check(&fault, "{a,b,c}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_scans_require_a_read_and_the_next_index() {
    let check = |position: &str, start: i64, expected: bool| {
        let source = format!(
            r#"
            fn agrees(x: Seq<Int>, y: Seq<Int>, i: Int) -> Bool {{
                if i == x.len() || i == y.len() {{ x.len() == y.len() }}
                else if x[i] != y[i] {{ false }}
                else {{ agrees(x, y, {position}) }}
            }}
            struct State {{ result: Bool }}
            impl State {{
                action init() -> State {{ State {{ result: agrees([3,1,2], [3,1,5], {start}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.result == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let step = "i + 1";
    assert_eq!(check(step, 0, false), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check(step, 3, true), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(step, 0, true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for invalid in [-1, 4] {
        let (pr, sym) = check(step, invalid, false);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    let (pr, sym) = check("i", 0, false);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_range_unions_stop_only_after_all_possible_additions() {
    let check = |rule: &str, expected: &str| {
        let source = format!(
            r#"
            fn grow(s: Set<Int>) -> Set<Int> {{
                let next = s | {{ i for i in 1..=3 if {rule} }};
                if next == s {{ s }} else {{ grow(next) }}
            }}
            struct State {{ found: Set<Int> }}
            impl State {{
                action init() -> State {{ State {{ found: grow({{0}}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.found == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let step = "(i - 1) in s";
    assert_eq!(check(step, "{0,1,2,3}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check("false", "{0}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(step, "{0,1,2}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // Even the final, stable union must be evaluated.
    let (pr, sym) = check("if 3 in s { 1 / (i - 1) == 0 } else { (i - 1) in s }", "{0,1,2,3}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn unsigned_addition_checks_conversions_and_decodes_full_width_values() {
    let check = |term: &str, expected: u8| {
        let source = format!(
            r#"
            struct State {{ byte: u8, tag: u64 }}
            impl State {{
                action init() -> State {{
                    State {{ byte: {term}, tag: 18446744073709551615u64 }}
                }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.byte == {expected} && self.tag == 18446744073709551615u64 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let wrapped = "255u8.wrapping_add(1)";
    for (term, expected) in [(wrapped, 0), ("250u8 + (5).to_u8()", 255)] {
        assert_eq!(check(term, expected), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(wrapped, 1);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    let SymbolicOutcome::InvariantViolated { trace, .. } = sym else { panic!("{sym:?}") };
    let [spock_ir::Value::BitVec(byte), spock_ir::Value::BitVec(tag)] = trace[0].fields.as_slice()
    else {
        panic!("{trace:?}")
    };
    assert_eq!((byte.bits(), byte.ty().width.bits()), (0, 8));
    assert_eq!((tag.bits(), tag.ty().width.bits()), (u64::MAX, 64));
    for bad in ["255u8 + 1", "(256).to_u8()", "(-1).to_u8()"] {
        let (pr, sym) = check(bad, 0);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{bad}: {pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{bad}: {sym:?}");
    }
    let (pr, sym) = check("1u8.saturating_add(1)", 2);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn sequence_comprehensions_keep_order_duplicates_and_guards() {
    let check = |term: &str, expected: &str| {
        let source = format!(
            r#"
            struct State {{ xs: Seq<Int> }}
            impl State {{
                action init() -> State {{ State {{ xs: {term} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.xs == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let nested = "[6 / j for i in 1..=2, j in [3, 0, i, i] if j != 0]";
    let ok = (ProveOutcome::Proved, SymbolicOutcome::Ok);
    assert_eq!(check(nested, "[2,6,6,2,3,3]"), ok);
    assert_eq!(check("[i for i in 2..2, j in [1 / 0]]", "[]"), ok);
    for wrong in ["[2,6,2,3]", "[2,3,3,2,6,6]"] {
        let (pr, sym) = check(nested, wrong);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    }
    for bad in ["[0 for i in [1 / 0] if false]", "[1 / i for i in 0..1]"] {
        let (pr, sym) = check(bad, "[]");
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    let (pr, sym) = check("[i for i in 0..=4096]", "[]");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn named_integer_sets_keep_deduplication_and_range_overflow() {
    let check = |value: &str, expected: i64| {
        let source = format!(
            r#"
            const N: Int = 2;
            const MEMBERS: Set<Int>;
            struct State {{ n: Int }}
            impl State {{
                action init() -> State {{ State {{ n: MEMBERS.len() }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.n == {expected} }}
            }}
            model m {{
                const MEMBERS = {value};
                init = State::init; next = State::next;
                invariants = [State::ok]; deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (value, n) in [("{1, N, 2}", 2), ("-1..=N", 4), ("1..N", 1), ("N..1", 0)] {
        assert_eq!(check(value, n), (ProveOutcome::Proved, SymbolicOutcome::Ok));
        let (pr, sym) = check(value, n + 1);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{value}: {pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{value}: {sym:?}");
    }
    let (pr, sym) = check("0..=9223372036854775807", 0);
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn remainder_folds_keep_signs_and_check_later_arithmetic() {
    let check = |step: &str, a: i64, b: i64, expected: i64| {
        let source = format!(
            r#"
            fn reduce(x: Int, y: Int) -> Int {{
                if y == 0 {{ x }} else {{ {step} }}
            }}
            struct State {{ result: Int }}
            impl State {{
                action init() -> State {{ State {{ result: reduce({a}, {b}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.result == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let step = "reduce(y, x % y)";
    for (x, y, n) in [(36, 15, 3), (36, -15, -3), (-7, 0, -7)] {
        assert_eq!(check(step, x, y, n), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(step, 36, -15, 3);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("reduce(y, x % y) + 1 / (y - 6)", 36, 15, 3);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check("reduce(y, x % 8)", 3, 3, 3);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn early_exit_preserves_the_last_countdown_test_and_argument_checks() {
    let check = |step: &str, stop: i64, expected: bool, members: &str| {
        let source = format!(
            r#"
            type Item;
            const MEMBERS: Set<Item>;
            fn reached(at: Int, n: Int) -> Bool {{
                if at == {stop} {{ true }} else if n == 0 {{ false }}
                else {{ reached({step}, n - 1) }}
            }}
            struct State {{ found: Bool }}
            impl State {{
                action init() -> State {{ State {{ found: reached(0, MEMBERS.len()) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.found == {expected} }}
            }}
            model m {{
                type Item = {{a,b,c}};
                const MEMBERS = {members};
                init = State::init; next = State::next; invariants = [State::ok]; deadlock = false;
            }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (stop, result) in [(0, true), (2, true), (3, false)] {
        assert_eq!(
            check("at + 1", stop, result, "{a,b}"),
            (ProveOutcome::Proved, SymbolicOutcome::Ok)
        );
    }
    assert_eq!(check("at + 1", 3, true, "{a,b,c}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("at + 1", 3, true, "{a,b}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("1 / (n - 1)", 3, false, "{a,b}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn projected_tuple_sets_count_distinct_keys_without_trusting_narrowing() {
    let check = |source: &str, count: i64| {
        let source = format!(
            r#"
            type Key = 1..=3;
            struct State {{ pairs: Set<(Key, Bool)> }}
            impl State {{
                action init() -> State {{ State {{ pairs: {{ (1, true), (1, false), (3, false) }} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ {{ k for (k, bit) in {source} }}.len() == {count} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    assert_eq!(check("self.pairs", 2), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("self.pairs", 3);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // A union can add keys outside the declared interval of the original field.
    let (pr, sym) = check("self.pairs | {(4, true)}", 2);
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(!matches!(sym, SymbolicOutcome::Ok), "{sym:?}");
}

#[test]
fn flattened_permutations_require_exact_membership_without_repeats() {
    let check = |input: &str, candidate: &str, remove: &str| {
        let source = format!(
            r#"
            fn orders(s: Set<Int>) -> Set<Seq<Int>> {{
                if s.is_empty() {{ {{[]}} }} else {{
                    {{{{[v] ++ rest for rest in orders(s - {{{remove}}})}} for v in s}}.flatten()
                }}
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: {candidate} in orders({input}) }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (input, candidate) in [("{1,2,1}", "[2,1]"), ("{1,2}", "[1,2]"), ("{}", "[]")] {
        assert_eq!(check(input, candidate, "v"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    for wrong in ["[1,1,2]", "[1]", "[1,2,3]"] {
        let (pr, sym) = check("{1,2}", wrong, "v");
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    }
    let (pr, sym) = check("{1,1 / 0}", "[1]", "v");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check("{1,2}", "[1,2]", "1");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn fixed_field_counts_keep_distinct_rows_and_reject_unfixed_slices() {
    let check = |predicate: &str, n: i64, k: i64| {
        let source = format!(
            r#"
            struct Row {{ tag: Int, bit: Bool, yes: Bool }}
            fn slice(rows: Set<Row>, t: Int) -> Set<Row> {{
                {{ r for r in rows if {predicate} }}
            }}
            fn counts(xs: Set<Row>) -> Bool {{
                xs.len() == {n} && {{ r for r in xs if r.yes }}.len() == {k}
            }}
            struct State {{ valid: Bool }}
            impl State {{
                action init() -> State {{
                    let rows = {{
                        Row {{ tag: 4, bit: false, yes: false }},
                        Row {{ tag: 4, bit: true, yes: true }},
                        Row {{ tag: 5, bit: true, yes: true }}
                    }};
                    let xs = slice(rows, 4);
                    State {{ valid: counts(xs) }}
                }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.valid }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let fixed = "r.tag == t && (r.bit || !r.yes)";
    assert_eq!(check(fixed, 2, 1), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    for (n, k) in [(3, 1), (2, 2)] {
        let (pr, sym) = check(fixed, n, k);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    }
    for moving in ["r.tag == t || r.bit", "r.tag == r.tag"] {
        let (pr, sym) = check(moving, 2, 1);
        assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn head_search_rejects_missing_keys_and_takes_the_first_match() {
    let check = |arg: &str, key: i64, answer: i64| {
        let source = format!(
            r#"
            fn lookup(xs: Seq<(Int,Int)>, key: Int) -> Int {{
                if xs.head().1 == key {{ xs.head().0 }} else {{ lookup({arg}, key) }}
            }}
            struct State {{ value: Int }}
            impl State {{
                action init() -> State {{ State {{ value: lookup([(5,1),(6,2),(7,2)], {key}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.value == {answer} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    assert_eq!(check("xs.tail()", 2, 6), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("xs.tail()", 2, 7);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("xs.tail()", 3, 6);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check("xs", 2, 6);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn enabled_record_choice_must_use_the_first_match_per_binder() {
    let check = |last: i64, enabled: bool, ids: &str, via_map: bool| {
        let choice = "(choose row in rows { row.key == i }).val";
        let result = if via_map { format!("table[{choice}]") } else { choice.to_owned() };
        let source = format!(
            r#"
            struct Entry {{ key: Int, val: Int }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: true }} }}
                action next(self) -> State {{ self }}
                action lookup(self) -> State {{
                    let rows = {{ Entry {{ key: 1, val: 4 }}, Entry {{ key: 2, val: 9 }},
                                  Entry {{ key: 2, val: 5 }}, Entry {{ key: 3, val: 8 }} }};
                    let table = {{4 -> 4, 5 -> 5, 9 -> 9}};
                    require all i in {ids} {{
                        {result} == if i == 1 {{ 4 }} else {{ {last} }}
                    }};
                    self
                }}
                fn valid(self) -> Bool {{ enabled(self.lookup()) == {enabled} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (value, enabled) in [(5, true), (9, false)] {
        assert_eq!(
            check(value, enabled, "{1,2}", false),
            (ProveOutcome::Proved, SymbolicOutcome::Ok)
        );
    }
    assert_eq!(check(5, true, "{1,2}", true), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    // Selecting just any matching row would enable the branch for 9.
    let (pr, sym) = check(9, true, "{1,2}", true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // Exhausted witness search and a missing key are evaluation faults.
    for (ids, map) in [("{4}", false), ("{3}", true)] {
        let (pr, sym) = check(5, false, ids, map);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
}

#[test]
fn filtered_integer_pair_counts_respect_filters_and_projection_order() {
    let check = |output: &str, filter: &str, n: i64| {
        let source = format!(
            r#"
            fn count() -> Int {{
                let points = {{ (x, y) for x in -1..=1, y in 2..4 if x != 0 }};
                {{ {output} for (x, y) in points if {filter} }}.len()
            }}
            struct State {{ n: Int }}
            impl State {{
                action init() -> State {{ State {{ n: count() }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.n == {n} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let keep = "x + y > 1";
    assert_eq!(check("(x, y)", keep, 3), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check("(x, y)", keep, 4);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("(x, y)", "1 / (x - 1) == 0", 0);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    // Reusing the old coordinate bounds after a swap would give zero.
    let (pr, sym) = check("(y, x)", keep, 0);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn multiplicative_countdowns_check_bounds_and_short_circuit() {
    let check = |step: &str, property: &str| {
        let source = format!(
            r#"
            fn scale(n: Int) -> Int {{
                if n == 0 {{ 2 }} else {{ {step} }}
            }}
            struct State {{ n: Int }}
            impl State {{
                action init() -> State {{ State {{ n: 3 }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ {property} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let step = "3 * scale(n - 1)";
    for ok in [
        "scale(0) == 2",
        "exists i in 0..=100 { scale(i) == 54 }",
        "self.n != 3 || scale(self.n) == 54",
    ] {
        assert_eq!(check(step, ok), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(step, "self.n != 3 || scale(self.n) == 53");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for fault in ["scale(62) > 0", "scale(-9223372036854775808) > 0"] {
        let (pr, sym) = check("2 * scale(n - 1)", fault);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    let (pr, sym) = check("3 * scale(n)", "scale(3) == 54");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn indexed_record_sets_check_presence_and_length_before_emptiness() {
    let check = |messages: &str, key: i64, expected: bool| {
        let source = format!(
            r#"
            struct Msg {{ n: Int }}
            struct State {{ queues: Map<Int, Set<Msg>> }}
            impl State {{
                action init() -> State {{ State {{ queues: {{0 -> {messages}}} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.queues[{key}].is_empty() == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let one = "{Msg { n: 1 }}";
    for (rows, empty) in [("{}", true), (one, false)] {
        assert_eq!(check(rows, 0, empty), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(one, 0, true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check(one, 1, true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let huge = "{ Msg { n: i } for i in 0..=9223372036854775806 } | {Msg { n: -1 }}";
    let (pr, sym) = check(huge, 0, false);
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(!matches!(sym, SymbolicOutcome::Ok), "{sym:?}");
}

#[test]
fn indexed_right_folds_respect_order_bounds_and_combiner_faults() {
    let check = |step: &str, position: &str, start: i64, expected: i64| {
        let source = format!(
            r#"
            const END: Int = 0;
            fn combine(x: Int, acc: Int) -> Int {{ {step} }}
            fn fold(xs: Seq<Int>, i: Int) -> Int {{
                if i == xs.len() {{ END }} else {{ combine(xs[i], fold(xs, {position})) }}
            }}
            struct State {{ result: Int }}
            impl State {{
                action init() -> State {{ State {{ result: fold([2,5,3], {start}) }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ self.result == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let combine = "x + 10 * acc";
    for (start, n) in [(0, 352), (1, 35), (3, 0)] {
        assert_eq!(check(combine, "i + 1", start, n), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(combine, "i + 1", 0, 253);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    for (op, start) in [(combine, -1), (combine, 4), ("acc + 1 / (x - 5)", 0)] {
        let (pr, sym) = check(op, "i + 1", start, 0);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    }
    let (pr, sym) = check(combine, "i", 0, 352);
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn set_intersection_emptiness_checks_both_operands_and_size() {
    let check = |left: &str, right: &str, expected: bool| {
        let source = format!(
            r#"
            fn disjoint(a: Set<(Int,Int)>, b: Set<(Int,Int)>) -> Bool {{ (a & b).is_empty() }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: disjoint({left} | {{}}, {right} | {{}}) }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.ok == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let point = "{(1,2)}";
    assert_eq!(check(point, "{(2,1)}", true), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    assert_eq!(check(point, point, false), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(point, point, true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("{}", "{(1,1 / 0)}", true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let huge = "{ (i,0) for i in 0..=9223372036854775806 } | {(-1,0)}";
    let (pr, sym) = check(huge, huge, false);
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(!matches!(sym, SymbolicOutcome::Ok), "{sym:?}");
}

#[test]
fn local_integer_sets_require_capacity_before_singleton_tests() {
    let check = |values: &str, expected: bool| {
        let source = format!(
            r#"
            struct State {{ groups: Set<Set<Int>>, ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ groups: {{{values}}}, ok: true }} }}
                action next(self) -> State {{
                    require self.groups == {{{values}}};
                    any group in self.groups {{
                        State {{ groups: self.groups, ok: (group.len() == 1) == {expected} }}
                    }}
                }}
                fn valid(self) -> Bool {{
                    self.ok && (self.groups != {{{values}}}
                        || all group in self.groups {{ group.is_empty() == (group == {{}}) }})
                }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (group, expected) in [("(1 + 1)..2", false), ("(7 + 1)..=8", true)] {
        assert_eq!(check(group, expected), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check("(7 + 1)..=8", false);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("(0..=9223372036854775806) | {-1}", false);
    assert!(!matches!(pr, ProveOutcome::Proved), "{pr:?}");
    assert!(!matches!(sym, SymbolicOutcome::Ok), "{sym:?}");
}

#[test]
fn sequence_permutations_preserve_multiplicity_and_require_exact_slices() {
    let check = |source: &str, candidate: &str, start: &str| {
        let src = format!(
            r#"
            fn orders(s: Seq<Int>) -> Set<Seq<Int>> {{
                if s.is_empty() {{ {{[]}} }} else {{
                    {{ [s[i]] ++ t for i in 0..s.len(),
                        t in orders(s.slice(0,i) ++ s.slice({start},s.len())) }}
                }}
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: {candidate} in orders({source}) }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&src, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let input = "[1,2,1]";
    for (s, t) in [("[]", "[]"), (input, "[1,1,2]"), (input, "[2,1,1]")] {
        assert_eq!(check(s, t, "i + 1"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    for wrong in ["[1,2,2]", "[1,2]", "[1,2,1,1]"] {
        let (pr, sym) = check(input, wrong, "i + 1");
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    }
    let (pr, sym) = check("[1 / 0]", "[1]", "i + 1");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check(input, input, "i");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn map_walks_require_a_defined_exit_and_a_fixed_receiver() {
    let check = |stop: bool, target: &str, expected: i64, token: &str| {
        let source = format!(
            r#"
            type Key = 1..=3;
            struct State {{ done: Map<Key,Bool>, link: Map<Key,Option<Key>>, ok: Bool }}
            impl State {{
                fn follow(self, k: Key, t: Int) -> Key {{
                    if self.done[k] {{ k }} else {{
                        match self.link[k] {{
                            Some(v) => self.follow(v,{token}),
                            None => k,
                        }}
                    }}
                }}
                action init() -> State {{ State {{
                    done: {{1 -> false, 2 -> false, 3 -> {stop}}},
                    link: {{1 -> Some(2), 2 -> Some(3), 3 -> {target}}},
                    ok: true,
                }} }}
                action next(self) -> State {{
                    require self.done == {{1 -> false, 2 -> false, 3 -> {stop}}};
                    require self.link == {{1 -> Some(2), 2 -> Some(3), 3 -> {target}}};
                    Self {{ ..self, ok: self.follow(1,0) == {expected} }}
                }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() }).outcome;
        (pr, sym)
    };
    for (stop, target) in [(true, "Some(1)"), (false, "None")] {
        assert_eq!(check(stop, target, 3, "t"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(true, "Some(1)", 2, "t");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check(false, "Some(1)", 1, "t");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
    let (pr, sym) = check(true, "Some(1)", 3, "t + 1");
    assert!(matches!(pr, ProveOutcome::Error { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn ordered_set_choice_uses_size_then_the_first_different_member() {
    let check = |sets: &str, expected: &str| {
        let source = format!(
            r#"
            fn lookup(sets: Set<Set<Int>>, key: Int) -> Set<Int> {{
                choose s in sets {{ key in s }}
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: true }} }}
                action next(self) -> State {{ self }}
                fn valid(self) -> Bool {{ self.ok && lookup({sets}, 5) == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let sizes = "{{0,5},{5},{1}}";
    let tied = "{{5,9},{5,7}}";
    for (rows, first) in [(sizes, "{5}"), (tied, "{5,7}")] {
        assert_eq!(check(rows, first), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    for (rows, later) in [(sizes, "{0,5}"), (tied, "{5,9}")] {
        let (pr, sym) = check(rows, later);
        assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    }
    let (pr, sym) = check("{{1},{2}}", "{1}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn enabled_pair_search_requires_the_first_matching_key() {
    let check = |rows: &str, key: i64, value: &str, expected: bool| {
        let source = format!(
            r#"
            fn lookup(rows: Set<(Int, Int)>, key: Int) -> Int {{
                (choose row in rows {{ row.1 == key }}).0
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: true }} }}
                action next(self) -> State {{ self }}
                action branch(self) -> State {{
                    require lookup({rows}, {key}) == {value};
                    self
                }}
                fn valid(self) -> Bool {{ enabled(self.branch()) == {expected} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..Default::default() }).outcome;
        (pr, sym)
    };
    let rows = "{(5,1), (-7,1), (-9,2), (9223372036854775807,3)}";
    for (key, value) in [(1, "-7"), (3, "9223372036854775807")] {
        assert_eq!(check(rows, key, value, true), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    }
    let (pr, sym) = check(rows, 1, "5", true);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check(rows, 4, "5", false);
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_sequence_traversal_requires_the_exit_on_every_step() {
    let check = |n: i64, next: &str, expected: &str| {
        let source = format!(
            r#"
            fn path(i: Int) -> Seq<Int> {{
                if i <= 0 {{ [] }} else {{
                    let prev = {next};
                    path(prev) ++ [i]
                }}
            }}
            struct State {{ n: Int, ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ n: {n}, ok: true }} }}
                action next(self) -> State {{
                    require self.n == {n};
                    Self {{ ..self, ok: path(self.n) == {expected} }}
                }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() }).outcome;
        (pr, sym)
    };
    assert_eq!(check(4, "i - 1", "[1,2,3,4]"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(3, "i - 1", "[3,2,1]");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    // A partial path can make the comparison look either true or false.
    for expected in ["[2,3,4,5]", "[1,2,3,4,5]"] {
        let (pr, sym) = check(5, "i - 1", expected);
        assert!(matches!(pr, ProveOutcome::Unknown { .. }), "{pr:?}");
        assert!(matches!(sym, SymbolicOutcome::Unknown { .. }), "{sym:?}");
    }
    let (pr, sym) = check(1, "if i == 1 { 0 } else { i / 0 }", "[1]");
    assert_eq!((pr, sym), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(1, "(i / 0) * 0", "[1]");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Error { .. }), "{sym:?}");
}

#[test]
fn recursive_frontier_requires_an_empty_exit_even_through_a_helper() {
    let check = |edges: &str, expected: &str| {
        let source = format!(
            r#"
            type Node = 1..=5;
            fn visit(edges: Set<(Node,Node)>, todo: Set<Node>) -> Set<Node> {{
                if todo.is_empty() {{ {{}} }} else {{
                    let more = {{ v for v: Node if exists u in todo {{ (u,v) in edges }} }};
                    more | visit(edges, more)
                }}
            }}
            fn reach(edges: Set<(Node,Node)>) -> Set<Node> {{ visit(edges, {{1}}) }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: true }} }}
                action next(self) -> State {{ Self {{ ..self, ok: reach({edges}) == {expected} }} }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() }).outcome;
        (pr, sym)
    };
    let acyclic = "{(1,2),(1,3),(2,4)}";
    assert_eq!(check(acyclic, "{2,3,4}"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(acyclic, "{2,3}");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("{(1,2),(2,1)}", "{1,2}");
    assert!(matches!(pr, ProveOutcome::Unknown { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Unknown { .. }), "{sym:?}");
}

#[test]
fn recursive_push_checks_the_chosen_element_and_the_empty_exit() {
    let check = |input: &str, expected: &str| {
        let source = format!(
            r#"
            type Key = 1..=6;
            fn sorted(s: Set<Key>) -> Seq<Key> {{
                if s.is_empty() {{ [] }} else {{
                    let item = choose x in s {{ true }};
                    sorted(s - {{item}}).push(item)
                }}
            }}
            struct State {{ ok: Bool }}
            impl State {{
                action init() -> State {{ State {{ ok: true }} }}
                action next(self) -> State {{ Self {{ ..self, ok: sorted({input}) == {expected} }} }}
                fn valid(self) -> Bool {{ self.ok }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }}
            "#
        );
        let p = load(&source, "m");
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() }).outcome;
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() }).outcome;
        (pr, sym)
    };
    let input = "{2,1,4}";
    assert_eq!(check(input, "[4,2,1]"), (ProveOutcome::Proved, SymbolicOutcome::Ok));
    let (pr, sym) = check(input, "[1,2,4]");
    assert!(matches!(pr, ProveOutcome::Failed { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::InvariantViolated { .. }), "{sym:?}");
    let (pr, sym) = check("{1,2,3,4,5}", "[4,3,2,1]");
    assert!(matches!(pr, ProveOutcome::Unknown { .. }), "{pr:?}");
    assert!(matches!(sym, SymbolicOutcome::Unknown { .. }), "{sym:?}");
}
