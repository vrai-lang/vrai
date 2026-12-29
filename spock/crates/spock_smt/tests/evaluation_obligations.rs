//! F0017: evaluation obligations must survive folding, enabledness and induction.
use spock_engine::{Options as EngineOptions, Outcome as EngineOutcome, check as engine_check};
use spock_ir::Program;
use spock_smt::{
    ProveOptions, ProveOutcome, ProveReport, SymbolicOptions, SymbolicOutcome, check_symbolic,
    prove,
};

fn load(source: &str, model: &str) -> Program {
    spock_types::load_all("evaluation.spock", source, Some(model)).expect("valid spec")
}

fn proof(p: &Program) -> ProveReport {
    prove(p, &ProveOptions { no_cache: true, ..Default::default() })
}

fn symbolic(p: &Program) -> SymbolicOutcome {
    check_symbolic(p, &SymbolicOptions { depth: 3, ..Default::default() }).outcome
}

const SUM: &str = r#"
fn fold_sum(xs: Seq<Int>, acc: Int) -> Int {
    if xs.is_empty() { acc } else { fold_sum(xs.tail(), acc + xs.head()) }
}
"#;

// The first branch always enables far while the ranking is active. VC 4 still
// needs the arithmetic bounds of the second branch for every inductive state.
const FAIR: &str = r#"
struct State { x: Int, big: Int }
impl State {
    action init() -> State { State { x: 0, big: 0 } }
    action inc(self) -> State { require self.x < 2; Self { ..self, x: self.x + 1 } }
    action stay(self) -> State { self }
    action far_a(self) -> State { require self.x < 2; self.inc() }
    action far_b(self) -> State {
        require GUARD && self.x < 2;
        self.inc()
    }
    action far(self) -> State { any { self.far_a(), self.far_b() } }
    action next(self) -> State { any { self.inc(), self.stay() } }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 2 }
    fn done(self) -> Bool { self.x == 2 }
    fn left(self) -> Int { 2 - self.x }
    fn live() -> Temporal { eventually(State::done) }
}
model m {
    init = State::init; next = State::next; deadlock = false;
    fairness = [weakly_fair(State::far)];
    invariants = [State::bounded];
    properties = [State::live];
    rankings = [ranking(State::live, [(State::left, State::far)])];
}
"#;

fn assert_bounds_failure(source: &str, reason: &str) {
    let report = proof(&load(source, "m"));
    let ProveOutcome::Failed { failures } = &report.outcome else { panic!("{report:#?}") };
    assert!(
        failures
            .iter()
            .any(|f| f.label.contains("is enabled evaluation well-defined")
                && f.label.contains(reason)),
        "{failures:?}"
    );
    assert!(report.liveness.unwrap().certified.is_empty());
}

#[test]
fn enabled_checks_fold_arithmetic_in_later_branches() {
    assert_bounds_failure(
        &FAIR.replace("GUARD", "self.big + 9223372036854775807 > 0"),
        "integer overflow",
    );
    let source =
        format!("{SUM}{FAIR}").replace("GUARD", "fold_sum([9223372036854775807, self.big], 0) > 0");
    assert_bounds_failure(&source, "recursive fold");
    let bounded = source.replace("self.x <= 2", "self.x <= 2 && self.big == 0");
    let report = proof(&load(&bounded, "m"));
    assert_eq!(report.outcome, ProveOutcome::Proved);
    assert_eq!(report.liveness.unwrap().certified, ["State::live"]);
}

#[test]
fn enabled_keeps_non_arithmetic_fold_checks_guarded() {
    // The second branch is skipped. The division itself would fault,
    // but there is no MIN / -1 overflow to discharge on this branch.
    let source = format!("{SUM}{FAIR}")
        .replace("acc + xs.head()", "acc / xs.head()")
        .replace("GUARD", "fold_sum([0], 1) > 0");
    let report = proof(&load(&source, "m"));
    assert_eq!(report.outcome, ProveOutcome::Proved);
    assert_eq!(report.liveness.unwrap().certified, ["State::live"]);
}

#[test]
fn enabled_checks_unsigned_addition_in_later_branches() {
    let source = FAIR
        .replace("big: Int", "b: u8")
        .replace("big: 0", "b: 0u8")
        .replace("GUARD", "(self.b + 255u8) == 0u8");
    assert_bounds_failure(&source, "fixed-width integer overflow");
}

#[test]
fn enabled_checks_conversions_in_later_branches() {
    assert_bounds_failure(
        &FAIR
            .replace("big: Int", "big: Int, b: u8")
            .replace("big: 0", "big: 0, b: 0u8")
            .replace("GUARD", "self.big.to_u8() == self.b"),
        "fixed-width conversion out of range",
    );
}

const TRAVERSAL: &str = r#"
fn path(i: Int) -> Seq<Int> {
    if i <= 0 { [] } else { let prev = i - 1; path(prev) ++ [i] }
}
"#;

const MAP_STATE: &str = r#"
struct State { n: Int, ok: Bool, m: Map<Int, Int> }
impl State {
    action init() -> State {
        State { n: 2, ok: true, m: { 0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0, 4 -> 0 } }
    }
    action next(self) -> State {
        Self { n: self.n, ok: path(self.n).len() == self.n, m: self.m }
    }
    fn valid(self) -> Bool {
        self.ok && self.n >= 0 && (all k in self.m.keys() { k <= 4 }) && self.m[self.n] >= 0
    }
}
model m { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }
"#;

fn assert_exit_unknown(p: &Program) {
    let outcome = proof(p).outcome;
    assert!(
        matches!(&outcome, ProveOutcome::Unknown { unknowns }
        if unknowns.iter().any(|u| u.reason.contains("traversal"))),
        "{outcome:?}"
    );
}

#[test]
fn traversal_exit_cannot_assume_map_lookup_is_defined() {
    let p = load(&format!("{TRAVERSAL}{MAP_STATE}"), "m");
    assert_eq!(engine_check(&p, &EngineOptions::exact()).outcome, EngineOutcome::Ok);
    assert_eq!(symbolic(&p), SymbolicOutcome::Ok);
    assert_exit_unknown(&p);
}

#[test]
fn inconsistent_definedness_cannot_prove_traversal_exit() {
    let state = r#"
struct State { ok: Bool }
impl State {
    action init() -> State { State { ok: true } }
    action next(self) -> State { State { ok: path(5) == [1,2,3,4,5] } }
    fn valid(self) -> Bool { self.ok && (1 / 0 == 0 || true) }
}
model m { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }
"#;
    assert_exit_unknown(&load(&format!("{TRAVERSAL}{state}"), "m"));
}

#[test]
fn a_completed_traversal_can_still_refute_an_invariant() {
    let source = MAP_STATE.replace("path(self.n).len() == self.n", "path(3).len() == 2");
    let p = load(&format!("{TRAVERSAL}{source}"), "m");
    assert!(matches!(proof(&p).outcome, ProveOutcome::Failed { .. }));
    assert!(matches!(symbolic(&p), SymbolicOutcome::InvariantViolated { .. }));
}

#[test]
fn indexed_fold_preserves_uncertain_short_circuit_order() {
    let source = r#"
fn combine(x: Int, acc: Int) -> Int {
    if (exists s in {[], [1]} { if s == [] { true } else { 1 / 0 == 0 } }) { x + acc } else { 0 }
}
fn fold(xs: Seq<Int>, i: Int) -> Int {
    if i == xs.len() { 0 } else { combine(xs[i], fold(xs, i + 1)) }
}
struct State { total: Int }
impl State {
    action init_direct() -> State { State { total: combine(1, 2) } }
    action init_fold() -> State { State { total: fold([1, 2], 0) } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.total == 3 }
}
model m_direct { init = State::init_direct; next = State::next; invariants = [State::ok]; deadlock = false; }
model m_fold   { init = State::init_fold;   next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    for model in ["m_direct", "m_fold"] {
        let p = load(source, model);
        assert_eq!(engine_check(&p, &EngineOptions::exact()).outcome, EngineOutcome::Ok);
        let (pr, sym) = (proof(&p).outcome, symbolic(&p));
        assert!(
            matches!(&pr, ProveOutcome::Unknown { unknowns }
            if unknowns.iter().any(|u| u.reason.contains("evaluation order")))
                && matches!(&sym, SymbolicOutcome::Unknown { reason, .. } if reason.contains("evaluation order")),
            "{model}: {pr:?}, {sym:?}"
        );
    }
    let wrong = source.replace("1 / 0", "1 / 1").replace("self.total == 3", "self.total == 4");
    let p = load(&wrong, "m_fold");
    assert!(matches!(proof(&p).outcome, ProveOutcome::Failed { .. }));
    assert!(matches!(symbolic(&p), SymbolicOutcome::InvariantViolated { .. }));
}

#[test]
fn checked_bitvec_faults_follow_enabled_and_quantifier_evaluation() {
    let src = r#"
struct State { x: u8 }
impl State {
    action init() -> State { State { x: 255u8 } }
    action next(self) -> State { self }
    action over(self) -> State { State { x: self.x + 1u8 } }
    fn valid(self) -> Bool { BODY }
}
model m { init = State::init; next = State::next; invariants = [State::valid]; deadlock = false; }
"#;
    let model = |body| load(&src.replace("BODY", body), "m");
    let enabled = model("enabled(self.over())");
    assert!(matches!(
        engine_check(&enabled, &EngineOptions::exact()).outcome,
        EngineOutcome::Error { .. }
    ));
    let bounded = symbolic(&enabled);
    assert!(
        matches!(&bounded, SymbolicOutcome::Error { message, .. } if message.contains("overflow")),
        "{bounded:?}"
    );
    let outcome = proof(&enabled).outcome;
    assert!(
        matches!(&outcome, ProveOutcome::Failed { failures } if failures.iter().any(|f|
        f.kind == spock_smt::ObligationKind::WellDefined && f.label.contains("overflow"))),
        "{outcome:?}"
    );

    // False is the first witness. Evaluating the other binding would overflow.
    let first = model("exists b: Bool { 255u8 + (if b { 1u8 } else { 0u8 }) == 255u8 }");
    assert_eq!(engine_check(&first, &EngineOptions::exact()).outcome, EngineOutcome::Ok);
    assert_eq!(symbolic(&first), SymbolicOutcome::Ok);
    assert_eq!(proof(&first).outcome, ProveOutcome::Proved);
}
