//! F0029, #608. Compare plain inlining and terminal invocations. No program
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

#[cfg(feature = "experimental-terminal-actions")]
#[test]
fn terminal_calls_keep_the_cycle_action_ids_and_source_sites() {
    let original = spock_types::load("two_phase_handshake.spock", SOURCE, Some("mc")).unwrap();
    let terminal = original.terminal_choice().unwrap();
    assert_eq!(bind_count(&terminal), 0);
    assert_eq!(cycle(&terminal), cycle(&original));
    assert_eq!(terminal.files, original.files);
    assert_eq!(terminal.fns, original.fns);
    assert_eq!(terminal.total_actions, terminal.compute_total_actions());
    assert_eq!(terminal.terminal_calls.len(), 2);
    for (site, name) in terminal.terminal_calls.iter().zip(["producer_step", "consumer_step"]) {
        let call = &SOURCE[site.call.lo as usize..site.call.hi as usize];
        assert_eq!(call, format!("self.{name}()"));
        assert_eq!(&SOURCE[site.receiver.lo as usize..site.receiver.hi as usize], "self");
        assert_eq!(terminal.actions[site.target.index()], original.actions[site.target.index()]);
    }
    let mut restored: Program =
        serde_json::from_slice(&serde_json::to_vec(&terminal).unwrap()).unwrap();
    restored.validate().unwrap();
    assert_eq!(cycle(&restored), cycle(&original));
    let mut forged = restored.clone();
    forged.terminal_calls[0].receiver.hi -= 1;
    assert!(forged.validate().is_err());
    forged = restored.clone();
    forged.terminal_calls[0].target = forged.terminal_calls[1].target;
    assert!(forged.validate().is_err());
    restored.terminal_calls.swap(0, 1);
    assert!(restored.validate().is_err());
    assert_eq!(bind_count(&original), 2);
}

#[cfg(feature = "experimental-terminal-actions")]
#[test]
fn terminal_lowering_rejects_nonidentity_and_nested_binds() {
    let p = spock_types::load("two_phase_handshake.spock", SOURCE, Some("mc")).unwrap();
    let next = p.model.next.index();
    let mut changed = p.clone();
    let Step::Any(arms) = &mut changed.actions[next].body else { panic!("expected choice") };
    let Step::Bind { then, .. } = &mut arms[0] else { panic!("expected bind") };
    let Step::Yield(out) = then.as_mut() else { panic!("expected yield") };
    out.kind = ExprKind::Local(LocalId(0));
    changed.validate().unwrap();
    assert!(changed.terminal_choice().is_err());
    let mut nested = p.clone();
    let mut other = p.actions[next].clone();
    other.name = "State::other".into();
    nested.actions.push(other);
    nested.validate().unwrap();
    assert!(nested.terminal_choice().is_err());
}

#[cfg(not(feature = "experimental-terminal-actions"))]
#[test]
fn disabled_engine_refuses_terminal_metadata_instead_of_discarding_it() {
    let p = spock_types::load("two_phase_handshake.spock", SOURCE, Some("mc")).unwrap();
    let mut candidate = inline_fixture(&p);
    let Step::Any(arms) = &p.actions[p.model.next.index()].body else { panic!("choice") };
    for arm in arms {
        let Step::Bind { action, args, then, .. } = arm else { panic!("bind") };
        let Step::Yield(out) = then.as_ref() else { panic!("yield") };
        candidate.terminal_calls.push(spock_ir::terminal::Invocation {
            target: *action,
            call: out.span,
            receiver: args[0].span,
            argument: None,
        });
    }
    let restored: Program =
        serde_json::from_slice(&serde_json::to_vec(&candidate).unwrap()).unwrap();
    assert_eq!(restored.terminal_calls, candidate.terminal_calls);
    let outcome = check_on(&restored, &Options::default(), Backend::Vm).outcome;
    assert!(matches!(outcome, Outcome::Error { .. }), "{outcome:?}");
}

#[cfg(feature = "experimental-terminal-actions")]
#[test]
fn terminal_calls_keep_the_first_invariant_violation_and_its_trace() {
    let broken = SOURCE.replace("self.p in {0, 1}", "self.p in {0, 0}");
    let original = spock_types::load("broken.spock", &broken, Some("mc")).unwrap();
    let terminal = original.terminal_choice().unwrap();
    let options = Options { workers: 1, ..Options::default() };
    let violation = check_on(&original, &options, Backend::Vm).outcome;
    assert!(matches!(&violation, Outcome::InvariantViolated { trace, .. }
        if trace.len() == 2 && trace[1].action == Some(terminal.terminal_calls[0].target)));
    assert_eq!(check_on(&terminal, &options, Backend::Vm).outcome, violation);
}

#[cfg(feature = "experimental-terminal-actions")]
#[test]
fn restored_terminal_expansion_respects_the_same_aggregate_limit() {
    let mut source = spock_types::load("two_phase_handshake.spock", SOURCE, Some("mc")).unwrap();
    let mut candidate = source.terminal_choice().unwrap();
    let next = source.model.next.index();
    let first = candidate.terminal_calls[0].target.index();
    let second = candidate.terminal_calls[1].target.index();
    // One Any plus its children, then the other arm's single Stop.
    for (children, allowed) in [(65_534, true), (65_535, false)] {
        let bodies = vec![Step::Any(vec![Step::Stop; children]), Step::Stop];
        for p in [&mut source, &mut candidate] {
            p.actions[first].body = bodies[0].clone();
            p.actions[second].body = bodies[1].clone();
        }
        source.validate().unwrap();
        assert_eq!(source.terminal_choice().is_ok(), allowed);
        candidate.actions[next].body = Step::Any(bodies);
        let restored: Program =
            serde_json::from_slice(&serde_json::to_vec(&candidate).unwrap()).unwrap();
        assert_eq!(restored.validate().is_ok(), allowed, "restored {} nodes", children + 2);
    }
}
