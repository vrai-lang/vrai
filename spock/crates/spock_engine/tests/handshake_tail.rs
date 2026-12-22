//! F0029, #608. Negative control for plain tail inlining. Neither program
//! enters a certificate provider. Keep the original bind-bearing input.
use spock_engine::walk::Walk;
use spock_engine::{Backend, Options, Outcome, Value, check_on, walk};
use spock_ir::{ActionId, ExprKind, LocalId, Program, Step};

const SOURCE: &str = include_str!("../../../specs/two_phase_handshake.spock");

fn bind_count(p: &Program) -> usize {
    p.actions.iter().flat_map(|a| a.body.nodes()).filter(|s| matches!(s, Step::Bind { .. })).count()
}

// Only for this fixture. Both helpers have exactly the caller's self in
// slot zero and no other locals. Copying their bodies retains expression
// spans and the declaration table, but loses the VM's naming frame.
fn inline_fixture(p: &Program) -> Program {
    let next = p.model.next.index();
    let Step::Any(arms) = &p.actions[next].body else { panic!("expected a choice") };
    assert_eq!(arms.len(), 2);
    let bodies = arms
        .iter()
        .map(|arm| {
            let Step::Bind { action, args, local, then } = arm else { panic!("expected a call") };
            assert!(matches!(then.as_ref(), Step::Yield(e) if e.kind == ExprKind::Local(*local)));
            assert_eq!(args.len(), 1);
            assert_eq!(args[0].kind, ExprKind::Local(LocalId(0)));
            let helper = &p.actions[action.index()];
            assert_eq!((helper.params, helper.locals.len()), (1, 1));
            assert_eq!(p.actions[next].locals[0].ty, helper.locals[0].ty);
            helper.body.clone()
        })
        .collect();
    let mut candidate = p.clone();
    candidate.actions[next].body = Step::Any(bodies);
    candidate.total_actions = candidate.compute_total_actions();
    candidate.validate().unwrap();
    candidate
}

fn cycle(p: &Program) -> Vec<ActionId> {
    let options = Options { workers: 1, ..Options::default() };
    let search = check_on(p, &options, Backend::Vm);
    assert_eq!(search.outcome, Outcome::Ok);
    assert_eq!((search.distinct, search.generated, search.depth), (4, 5, 4));
    assert!(search.unchecked.is_empty());
    let request = Walk { seed: 1, steps: 4, ..Walk::default() };
    assert_eq!(walk(p, &options, &request).outcome, Outcome::Ok);
    let trace = request.found.into_inner().unwrap().trace;
    assert_eq!(trace.len(), 5);
    for (state, (a, b)) in trace.iter().zip([(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]) {
        assert_eq!(state.fields, [Value::Int(a), Value::Int(b), Value::Int(0)]);
        assert!(state.args.is_empty());
    }
    trace.iter().skip(1).map(|s| s.action.expect("named step")).collect()
}

#[test]
fn copying_tail_bodies_preserves_the_cycle_but_loses_action_identity() {
    let original = spock_types::load("two_phase_handshake.spock", SOURCE, Some("mc")).unwrap();
    original.validate().unwrap();
    assert_eq!(bind_count(&original), 2);
    let candidate = inline_fixture(&original);
    assert_eq!(bind_count(&candidate), 0);
    let names = cycle(&original)
        .into_iter()
        .map(|id| original.actions[id.index()].name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "State::producer_step",
            "State::consumer_step",
            "State::producer_step",
            "State::consumer_step"
        ]
    );
    assert_eq!(cycle(&candidate), [original.model.next; 4]);
}
