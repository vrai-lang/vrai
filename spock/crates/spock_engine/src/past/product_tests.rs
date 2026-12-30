use spock_ir::{ActionId, Fairness, FnId, Span, TypeId};

use super::*;
use crate::past::{Node, NodeId};

fn model() -> Model {
    Model {
        name: "past".into(),
        init: ActionId(0),
        next: ActionId(1),
        hidden: vec![],
        inputs: None,
        environment: None,
        log: None,
        assumptions: vec![],
        assumptions_only: false,
        invariants: vec![],
        covers: vec![],
        inductive: vec![],
        step_properties: vec![],
        constraints: vec![],
        step_constraints: vec![],
        properties: vec![],
        fairness: vec![],
        symmetry: vec![],
        view: None,
        deadlock: false,
        terminal: None,
        refinements: Vec::new(),
        rankings: Vec::new(),
        closure: Vec::new(),
        span: Span { file: 0, lo: 10, hi: 20 },
    }
}

fn at(state: u32, target: &u32) -> Result<bool, Error> {
    Ok(state == *target)
}

#[test]
fn diamond_keeps_distinct_histories_at_the_join() {
    let graph = Graph::new(5, &[(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]);
    let seeds = [false, false, false, false, true];
    // Both histories can park fairly at 4. Swap which branch satisfies
    // once(ready) so keeping only the first history at 3 loses a failure.
    for (ready, skipped) in [(1, 2), (2, 1)] {
        let nodes = vec![
            Node::Atom(ready),
            Node::Once(NodeId(0)),
            Node::Atom(4),
            Node::Implies(NodeId(2), NodeId(1)),
        ];
        let plan = MonitorPlan::new(nodes, &[NodeId(3)]).unwrap();
        let expected = Some(Failure { root: 0, states: vec![0, skipped, 3, 4] });
        assert_eq!(check(&model(), &graph, &[0], &plan, None, at).unwrap(), expected);
        let fair = check_with_fair_cycles(&graph, &[0], &plan, None, Some(&seeds), at);
        assert_eq!(fair.unwrap(), expected);
    }
}

#[test]
fn nearest_failure_wins_across_initial_states_and_roots() {
    let graph = Graph::new(5, &[(0, 2), (2, 4), (1, 3)]);
    let nodes = vec![Node::Atom(4), Node::Not(NodeId(0)), Node::Atom(3), Node::Not(NodeId(2))];
    let plan = MonitorPlan::new(nodes, &[NodeId(1), NodeId(3)]).unwrap();
    let failure = check(&model(), &graph, &[0, 1], &plan, None, at).unwrap();
    assert_eq!(failure, Some(Failure { root: 1, states: vec![1, 3] }));
    let closed = [false, false, false, true, true];
    let fair = check_with_fair_cycles(&graph, &[0, 1], &plan, None, Some(&closed), at);
    assert_eq!(fair.unwrap(), failure);

    // The nearer failure at 3 is trapped. Only the longer history can continue fairly.
    let seeds = [false, false, false, false, true];
    let fair = check_with_fair_cycles(&graph, &[0, 1], &plan, None, Some(&seeds), at);
    assert_eq!(fair.unwrap(), Some(Failure { root: 0, states: vec![0, 2, 4] }));
}

#[test]
fn earliest_eligible_failure_precedes_the_fair_cycle() {
    // 1 is trapped. Both 2 and 3 can reach the fair cycle 4 -> 5 -> 4.
    // Waiting for a seed would incorrectly return 0 -> 2 -> 4.
    let graph = Graph::new(6, &[(0, 1), (0, 2), (0, 3), (2, 4), (3, 4), (4, 5), (5, 4)]);
    let seeds = [false, false, false, false, true, false];
    let nodes = vec![Node::Atom(()), Node::Historically(NodeId(0))];
    let plan = MonitorPlan::new(nodes, &[NodeId(1)]).unwrap();
    let safe = |s, _: &()| Ok(!matches!(s, 1 | 3 | 4));
    let ordinary = check(&model(), &graph, &[0], &plan, None, safe).unwrap();
    assert_eq!(ordinary, Some(Failure { root: 0, states: vec![0, 1] }));
    let fair = check_with_fair_cycles(&graph, &[0], &plan, None, Some(&seeds), safe);
    assert_eq!(fair.unwrap(), Some(Failure { root: 0, states: vec![0, 3] }));
}

#[test]
fn trapped_initial_failure_does_not_hide_another_initial_failure() {
    let graph = Graph::new(3, &[(1, 2)]);
    let seeds = [false, false, true];
    let nodes = vec![Node::Atom(()), Node::Previously(NodeId(0))];
    let plan = MonitorPlan::new(nodes, &[NodeId(1)]).unwrap();
    let fair = check_with_fair_cycles(&graph, &[0, 1], &plan, None, Some(&seeds), |_, _| Ok(true));
    assert_eq!(fair.unwrap(), Some(Failure { root: 0, states: vec![1] }));
}

#[test]
fn a_finite_stutter_can_precede_a_fair_change() {
    let graph = Graph::new(2, &[(0, 1)]);
    let seeds = [false, true];
    // A stutter at 0 makes previously(0) true while prev_distinct(0) stays false.
    let nodes = vec![
        Node::Atom(0),
        Node::Previously(NodeId(0)),
        Node::PrevDistinct(NodeId(0)),
        Node::Implies(NodeId(1), NodeId(2)),
    ];
    let plan = MonitorPlan::new(nodes, &[NodeId(3)]).unwrap();
    let fair = check_with_fair_cycles(&graph, &[0], &plan, Some(1), Some(&seeds), at);
    assert_eq!(fair.unwrap(), Some(Failure { root: 0, states: vec![0, 0] }));
}

#[test]
fn a_trap_without_an_eligible_failure_is_inconclusive_even_if_all_roots_hold() {
    let graph = Graph::new(3, &[(0, 1), (0, 2)]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    for seeds in [[false, false, true], [false; 3]] {
        for safe_at_one in [false, true] {
            let safe = |s, _: &()| Ok(s != 1 || safe_at_one);
            let result = check_with_fair_cycles(&graph, &[0], &plan, None, Some(&seeds), safe);
            assert_eq!(result.unwrap_err().kind, ErrorKind::Fairness);
        }
    }
}

#[test]
fn missing_or_malformed_seeds_cannot_decide_even_an_initial_failure() {
    let graph = Graph::new(2, &[(0, 1)]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let malformed: [Option<&[bool]>; 4] = [None, Some(&[]), Some(&[true]), Some(&[true; 3])];
    for seeds in malformed {
        let result = check_with_fair_cycles(&graph, &[0], &plan, None, seeds, |_, _| Ok(false));
        let error = result.unwrap_err();
        assert_eq!(error.kind, ErrorKind::Fairness);
        assert!(error.message.contains("fair cycle seeds"));
    }
    let seeds = [false, true];
    let empty = check_with_fair_cycles(&graph, &[], &plan, None, Some(&seeds), |_, _| Ok(true));
    assert_eq!(empty.unwrap_err().kind, ErrorKind::EmptyInit);
    let invalid =
        check_with_fair_cycles(&graph, &[0, 2], &plan, None, Some(&seeds), |_, _| Ok(false));
    assert!(invalid.unwrap_err().message.contains("outside the reachable graph"));
}

#[test]
fn an_atom_fault_after_a_trapped_failure_stops_the_search() {
    let graph = Graph::new(3, &[(0, 1), (0, 2)]);
    let seeds = [false, false, true];
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let fault = Error::undefined("undefined predicate").at(model().span);
    let atom = |s, _: &()| match s {
        1 => Ok(false),
        2 => Err(fault.clone()),
        _ => Ok(true),
    };
    let result = check_with_fair_cycles(&graph, &[0], &plan, None, Some(&seeds), atom);
    assert_eq!(result.unwrap_err(), fault);
}

#[test]
fn fair_success_requires_product_closure_within_the_limit() {
    let graph = Graph::new(3, &[(0, 1), (0, 2), (1, 2)]);
    let seeds = [false, false, true];
    // The root is a tautology, but once(1) has two possible values at 2.
    let nodes = vec![
        Node::Atom(1),
        Node::Once(NodeId(0)),
        Node::Not(NodeId(1)),
        Node::Or(NodeId(1), NodeId(2)),
    ];
    let plan = MonitorPlan::new(nodes, &[NodeId(3)]).unwrap();
    let run = |limit| check_with_fair_cycles(&graph, &[0], &plan, limit, Some(&seeds), at);
    assert!(run(Some(3)).unwrap_err().message.contains("exceed 3 distinct states"));
    assert_eq!(run(Some(4)).unwrap(), None);
}

#[test]
fn implicit_stutter_can_fail_at_a_dead_end() {
    let graph = Graph::new(1, &[]);
    let nodes = vec![Node::Atom(()), Node::Previously(NodeId(0)), Node::Not(NodeId(1))];
    let plan = MonitorPlan::new(nodes, &[NodeId(2)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(true)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 0] }));
    assert_eq!(check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(false)).unwrap(), None);
}

#[test]
fn refuses_product_over_limit_without_proving_safety() {
    let graph = Graph::new(2, &[(0, 1)]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let error = check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(true)).unwrap_err();
    assert!(error.message.contains("exceed 1 distinct states"));
    assert_eq!(check(&model(), &graph, &[0], &plan, Some(2), |_, _| Ok(true)).unwrap(), None);
}

#[test]
fn different_user_states_with_identical_atoms_are_not_stutters() {
    let graph = Graph::new(2, &[(0, 1)]);
    let nodes = vec![Node::Atom(()), Node::PrevDistinct(NodeId(0)), Node::Not(NodeId(1))];
    let plan = MonitorPlan::new(nodes, &[NodeId(2)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, None, |_, _| Ok(true)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 1] }));
}

#[test]
fn rejects_unsupported_models_even_with_empty_initial() {
    let mut view = model();
    view.view = Some(FnId(0));
    let mut symmetry = model();
    symmetry.symmetry.push(TypeId(0));
    let mut state_constraint = model();
    state_constraint.constraints.push(FnId(0));
    let mut step_constraint = model();
    step_constraint.step_constraints.push(FnId(0));
    let mut fair = model();
    fair.fairness.push(Fairness {
        strong: false,
        locals: vec![],
        binders: vec![],
        action: ActionId(1),
        args: vec![],
        changes: None,
        span: fair.span,
    });
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let single = Graph::new(1, &[]);
    let refused = check(&fair, &single, &[0], &plan, None, |_, _| Ok(false)).unwrap_err();
    assert!(refused.message.contains("fair extensions"));
    assert_eq!(refused.span, Some(fair.span));
    let graph = Graph::new(0, &[]);
    for (model, why) in [
        (view, "merge unequal"),
        (symmetry, "merge unequal"),
        (state_constraint, "omits successors"),
        (step_constraint, "omits successors"),
        (fair, "fair extensions"),
    ] {
        let error = check(&model, &graph, &[], &plan, None, |_, _| unreachable!()).unwrap_err();
        assert!(error.message.contains(why), "{}", error.message);
        assert_eq!(error.span, Some(model.span));
    }
    assert_eq!(check(&model(), &graph, &[], &plan, None, |_, _| unreachable!()).unwrap(), None);
}

#[test]
fn propagates_leaf_error_instead_of_proving_safety() {
    let graph = Graph::new(1, &[]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let error =
        check(&model(), &graph, &[0], &plan, None, |_, _| Err(Error::new("bad atom"))).unwrap_err();
    assert_eq!(error.message, "bad atom");
}
