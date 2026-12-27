use super::*;

const DDMIN: &str = include_str!("../../../../../specs/ddmin.spock");
const TIMEOUT: Duration = Duration::from_secs(4);

fn session() -> Session {
    Session::start(Solver::Z3, TIMEOUT, false).unwrap()
}

#[test]
fn sequence_overflows_without_the_search_rewrite() {
    let plus_zero = "exists i in 0..s.len() { s[i] == x + 0 }";
    let negated = "!(all i in 0..s.len() { s[i] != x })";
    for (membership, concat, abstract_sort) in [
        (negated, true, false),
        (plus_zero, true, false),
        ("exists i in 0..s.len() { s[i] >= x && s[i] <= x }", true, false),
        ("exists i in 0..(s ++ []).len() { s[i] == x }", true, false),
        (negated, false, false),
        (plus_zero, false, false),
        (plus_zero, false, true),
    ] {
        let mut source = DDMIN.replacen("exists i in 0..s.len() { s[i] == x }", membership, 1);
        if concat {
            source =
                source.replacen("let l = self.best.len();", "let l = (self.best ++ []).len();", 1);
        }
        if abstract_sort {
            source.insert_str(0, "type Unused;\n");
        }
        let program =
            spock_types::load_abstract("ddmin.spock", &source, Some("ddmin_monotone")).unwrap();
        let enc = encode_for(&program, Solver::Z3).unwrap();
        assert!(enc.search_preamble.is_none());
        assert_eq!(enc.has_abstract_model(), abstract_sort);
        let results = program_overflows(
            &program,
            &["ConcreteState::subset_hit"],
            Duration::from_millis(1250),
        );
        assert_no_short_overflows(results);
    }
}

#[test]
fn a_quantified_model_value_must_hold_without_the_query() {
    let sorts = "(declare-datatypes ((Key 0)) (((left) (right))))\n";
    let mut solver = session();
    solver.send(sorts).unwrap();
    assert_eq!(solver.check_sat().unwrap(), CheckSat::Sat);
    // Simulate a model inconsistent with an assertion. Reasserting the
    // premise during validation would make the second check vacuous.
    let valid = "(assert (forall ((k Key)) (or (= k left) (= k right))))\n";
    let invalid = "(assert (forall ((k Key)) (= k left)))\n";
    assert!(model_confirms(&mut solver, sorts, "", valid));
    assert!(!model_confirms(&mut solver, &format!("{sorts}{invalid}"), "", valid));
}

#[test]
fn a_ground_array_read_must_hold_without_the_query() {
    let sorts = "(declare-datatypes ((Key 0)) (((left) (right))))\n";
    let solver = session();
    // Z3 can leave a read of the last write unevaluated after eliminating
    // the quantifiers in a sequence comprehension.
    let read =
        "(select (store (store ((as const (Array Key Bool)) false) right true) left false) left)";
    let valid = format!("(let ((b {read})) (not b))");
    let invalid = format!("(let ((b {read})) b)");
    assert!(!valid_model_value(&solver, sorts, &invalid));
    assert!(valid_model_value(&solver, sorts, &valid));
}

const SIMPLE: &str = r#"
struct State { xs: Seq<Int> }
impl State {
    action init() -> State { State { xs: [1] } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;

// Valid SMT-LIB, but the assertion boundaries cannot be certified by
// model_confirms. Exercise rejection independently of Z3's model choices.
const UNCHECKABLE: &str = "(assert true) (assert true)\n";

#[test]
fn nonvacuity_needs_a_confirmed_assumption_model() {
    let program = spock_types::load_all("test.spock", SIMPLE, Some("m")).unwrap();
    let enc = encode_for(&program, Solver::Z3).unwrap();
    let options = ProveOptions { no_cache: true, ..Default::default() };
    assert!(nonvacuity::check(&enc, "(assert true)\n", &options, Instant::now()).is_none());
    let report = nonvacuity::check(&enc, UNCHECKABLE, &options, Instant::now())
        .expect("unchecked assumptions accepted");
    assert!(matches!(report.outcome, ProveOutcome::Unknown { .. }), "{report:?}");
    assert_eq!(report.unknowns[0].kind, ObligationKind::Vacuity);
}

#[test]
fn nonvacuity_needs_a_confirmed_initial_model() {
    for abstract_model in [true, false] {
        let source = if abstract_model { format!("type Unused;\n{SIMPLE}") } else { SIMPLE.into() };
        let program = spock_types::load_abstract("test.spock", &source, Some("m")).unwrap();
        let mut enc = encode_for(&program, Solver::Z3).unwrap();
        if abstract_model {
            enc.init_branches.clear();
        }
        enc.preamble.push_str(UNCHECKABLE);
        let report = nonvacuity::check(&enc, "", &ProveOptions::default(), Instant::now())
            .expect("unchecked init accepted");
        assert!(matches!(report.outcome, ProveOutcome::Unknown { .. }), "{report:?}");
        assert_eq!(report.unknowns[0].kind, ObligationKind::InitNonEmpty);
    }
}

#[test]
fn constant_checks_need_a_confirmed_prefix_model() {
    let program = spock_types::load_all("test.spock", SIMPLE, Some("m")).unwrap();
    let mut enc = encode_for(&program, Solver::Z3).unwrap();
    enc.const_checks.push(crate::encode::ConstCheck {
        name: "constant".into(),
        message: "false".into(),
        smt: "false".into(),
        span: program.model.span,
        preamble_end: enc.preamble.len(),
        uncertain_order: false,
    });
    let mut solver = session();
    assert!(matches!(
        check_const_checks(&enc, Solver::Z3, &mut solver).unwrap(),
        ConstCheckResult::Failed { .. }
    ));
    enc.preamble.push_str(UNCHECKABLE);
    enc.const_checks.last_mut().unwrap().preamble_end = enc.preamble.len();
    assert!(matches!(
        check_const_checks(&enc, Solver::Z3, &mut solver).unwrap(),
        ConstCheckResult::Unknown { .. }
    ));
}

#[test]
fn constant_overflow_needs_a_confirmed_model_under_assumptions() {
    let source = r#"
const BEST: Seq<Int>;
const IDX: Int;
fn has(xs: Seq<Int>, x: Int) -> Bool { exists i in 0..xs.len() { xs[i] == x } }
fn valid() -> Bool { has(BEST, 7) && IDX >= 0 && IDX < BEST.len() }
fn check_prod() -> Bool { IDX * BEST.len() >= 0 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; assumptions = [valid, check_prod]; deadlock = false; }
"#;
    let program = spock_types::load_abstract("test.spock", source, Some("m")).unwrap();
    let enc = encode_for(&program, Solver::Z3).unwrap();
    assert!(enc.search_preamble.is_some());
    assert!(
        enc.const_checks.iter().any(|ct| ct.message == "evaluating check_prod: integer overflow")
    );
    let result = check_const_checks(&enc, Solver::Z3, &mut session()).unwrap();
    match result {
        ConstCheckResult::Unknown { reason, .. } => {
            assert!(reason.contains("did not validate"), "{reason}")
        }
        ConstCheckResult::Failed { message, .. } => panic!("{message}"),
        ConstCheckResult::AllOk => panic!("unchecked"),
    }
}

fn with_step(source: &str, model: &str, target: &str, check: impl FnOnce(&Encoded<'_>, &VcTask)) {
    let program = spock_types::load_all("test.spock", source, Some(model)).unwrap();
    let options = ProveOptions { no_cache: true, timeout: TIMEOUT, ..Default::default() };
    let enc = encode_for(&program, Solver::Z3).unwrap();
    let assumptions = assumptions_smt(&enc);
    assert!(assumptions.trim().is_empty());
    let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).unwrap();
    let Plan { tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
    let task = tasks
        .iter()
        .find(|t| t.kind == ObligationKind::StepInductive && t.target.contains(target))
        .unwrap();
    check(&enc, task);
}

fn query(pre: &str, body: &str) -> CheckSat {
    let mut solver = session();
    solver.send(pre).unwrap();
    solver.send(body).unwrap();
    checked_sat(&mut solver, pre, "", body).unwrap()
}

#[test]
fn short_search_distinguishes_short_and_long_witnesses() {
    let source = include_str!("../../../tests/fixtures/long_search.spock");
    for (length, expected) in [(5, CheckSat::Unsat), (2, CheckSat::Sat)] {
        with_step(
            &source.replace(">= 5", &format!(">= {length}")),
            "wrong",
            "unmarked",
            |enc, t| {
                let pre = enc.search_preamble.as_deref().expect("native sequence search");
                assert!(t.body.contains("(spock_has_int "));
                let restricted = format!("{}{}", t.body, short_search_inputs(enc).unwrap());
                assert_eq!(query(pre, &restricted), expected);
                assert_eq!(query(pre, &t.body), CheckSat::Sat);
            },
        );
    }
}

#[test]
fn pointwise_sat_requires_full_preservation() {
    for (model, expected) in [("good", CheckSat::Unsat), ("bad", CheckSat::Sat)] {
        with_step(
            include_str!("../../../tests/fixtures/covered.spock"),
            model,
            "covered",
            |enc, t| {
                let fast = t.fast_bodies.first().expect("pointwise preservation");
                assert_eq!(query(&enc.preamble, fast), CheckSat::Sat);
                assert_eq!(query(&enc.preamble, &t.body), expected);
            },
        );
    }
}

#[test]
fn product_sample_must_allow_a_different_head() {
    // Keep both literals and the required first element, but let the
    // product overflow even with the small factor in the wrong model.
    let source = include_str!("../../../tests/fixtures/reverse_order.spock")
        .replace("len() == 2", "len() >= 2");
    let program = spock_types::load_all("test.spock", &source, Some("wrong")).unwrap();
    let enc = encode_for(&program, Solver::Z3).unwrap();
    let Plan { tasks, .. } = build_tasks(&enc, &[], Scope::Full, &ProveOptions::default());
    let pre = enc.search_preamble.as_deref().unwrap();
    let mut samples = tasks
        .iter()
        .filter(|t| t.body.contains("(spock_has_int "))
        .find_map(|t| sequence_product_samples(&enc, t))
        .expect("native search with a length product");
    assert_eq!(query(pre, &samples.next().expect("fixed head")), CheckSat::Unsat);
    assert_eq!(query(pre, &samples.next().expect("free positions")), CheckSat::Sat);
}

#[test]
fn empty_rows_exclude_a_real_violation() {
    with_step(
        include_str!("../../../tests/fixtures/inner_maps.spock"),
        "wrong",
        "unseen",
        |enc, t| {
            let empty = format!("{}{}", t.body, empty_inner_maps(enc).unwrap());
            assert_eq!(query(&enc.preamble, &empty), CheckSat::Unsat);
            assert_eq!(query(&enc.preamble, &t.body), CheckSat::Sat);
        },
    );
}

#[test]
fn pinning_record_payloads_excludes_a_real_violation() {
    with_step(
        include_str!("../../../tests/fixtures/record_payload.spock"),
        "second",
        "quiet",
        |enc, t| {
            let (uniform, pins) = uniform_record_witness(enc, &t.body).unwrap();
            assert_eq!(query(&enc.preamble, &format!("{uniform}{pins}")), CheckSat::Unsat);
            assert_eq!(query(&enc.preamble, &uniform), CheckSat::Sat);
        },
    );
}

#[test]
fn idle_queue_excludes_a_real_violation() {
    with_step(
        include_str!("../../../tests/fixtures/full_queues.spock"),
        "full",
        "safe",
        |enc, t| {
            let (short, idle) = short_queue_witnesses(enc, &t.body).unwrap();
            assert_eq!(query(&enc.preamble, &idle.unwrap()), CheckSat::Unsat);
            assert_eq!(query(&enc.preamble, &short), CheckSat::Sat);
        },
    );
}

#[test]
fn mixed_queues_need_the_unrestricted_query() {
    with_step(
        include_str!("../../../tests/fixtures/mixed_queues.spock"),
        "both",
        "safe",
        |enc, t| {
            let (short, idle) = short_queue_witnesses(enc, &t.body).unwrap();
            let (uniform, _) = uniform_record_witness(enc, &t.body).unwrap();
            for trial in [short, idle.unwrap(), uniform] {
                assert_eq!(query(&enc.preamble, &trial), CheckSat::Unsat);
            }
            assert!(!try_witness_early(enc, "", t));
            let (answer, _) =
                check_restarting(enc, &mut session(), "", t, &ProveOptions::default());
            assert_eq!(answer.unwrap(), CheckSat::Sat);
        },
    );
}
