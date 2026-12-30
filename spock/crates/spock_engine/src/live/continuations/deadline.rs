//! Deadline candidates need fairness and progress on the same suffix.
use super::*;
use crate::branch::Check;

/// One seed per reachable candidate suffices for backward closure. This
/// establishes existence only. A shortest fair tour could still just idle.
fn progress_seeds(
    plan: &Continuations,
    graph: &Graph,
    values: &Values<'_>,
    initial: &[u32],
) -> Result<Vec<bool>, Error> {
    if !std::ptr::eq(graph, values.graph) {
        return Err(fairness_error("fairness labels belong to a different graph"));
    }
    let mut search = PartSearch::new(&plan.predicates, 0, values, initial);
    // All reachable nodes are expanded. Keep their projection while visit_fair
    // borrows the product mutably to split components under strong fairness.
    let states: Vec<_> = search.product.nodes.iter().map(|&(s, _)| s).collect();
    let mut seeds = vec![false; graph.states()];
    for candidate in search.candidates {
        search.product.visit_fair(candidate, &mut |cycle| {
            let s = states[cycle.component[0] as usize];
            // In a strongly connected component, visiting two distinct graph
            // states forces an internal change. A fair tour can visit both.
            // A singleton may idle forever only at an original dead end.
            let changes = cycle.component.iter().any(|&n| states[n as usize] != s);
            if !changes && !graph.successors(s).is_empty() {
                return false;
            }
            seeds[s as usize] = true;
            true
        });
    }
    Ok(seeds)
}

#[derive(Clone, Copy, Debug)]
struct Clause<'a> {
    strong: bool,
    enabled: &'a [u32],
    taken: &'a [(u32, u32)],
}

/// Supply evaluated predicates directly. Enabledness need not be witnessed
/// by a Next edge. Taken labels use the graph's actual packed edge order.
fn fixture(graph: Graph, clauses: &[Clause<'_>]) -> (Continuations, Eval) {
    let mut planner = Planner { formula: true, ..Planner::default() };
    let mut fair = Vec::new();
    for (k, clause) in clauses.iter().enumerate() {
        fair.push(FairInstance {
            strong: clause.strong,
            enabled: planner.atom(FnId(2 * k as u32), false, &[]).pred,
            enabled_positive: true,
            taken: planner.atom(FnId(2 * k as u32 + 1), true, &[]).pred,
            taken_positive: true,
        });
    }
    let plan = Continuations::from_instances(planner, fair);
    let eval = Eval::new(&plan.predicates, Arc::new(graph));
    let mut bits = LocalBits::new(&eval);
    for (k, clause) in clauses.iter().enumerate() {
        for &s in clause.enabled {
            bits.set(&eval, k, s as usize);
        }
        for &(s, t) in clause.taken {
            let offset = eval.graph.successors(s).binary_search(&t).unwrap();
            bits.set(&eval, clauses.len() + k, eval.graph.edges(s).start + offset);
        }
    }
    bits.flush(&eval);
    (plan, eval)
}

/// Forward lasso oracle for tiny graphs. Enumerate walks, including repeated
/// visits to the anchor. Equal endpoint, visited states and taken clauses
/// have identical possible completions. No product or SCC search is involved.
fn fair_loop(graph: &Graph, anchor: u32, clauses: &[Clause<'_>]) -> bool {
    assert!(graph.states() <= 64 && clauses.len() <= 64);
    let mut walks = vec![(anchor, 1u64 << anchor, 0u64)];
    let mut seen = BTreeSet::new();
    while let Some((s, visited, taken)) = walks.pop() {
        if !seen.insert((s, visited, taken)) {
            continue;
        }
        for t in graph.successors(s).iter().copied().chain([s]) {
            let visits = visited | (1 << t);
            let mut takes = taken;
            for (k, clause) in clauses.iter().enumerate() {
                if s != t && clause.taken.contains(&(s, t)) {
                    takes |= 1 << k;
                }
            }
            // Include the closing pair before checking any obligation.
            if t == anchor && (visits.count_ones() > 1 || graph.successors(s).is_empty()) {
                let fair = clauses.iter().enumerate().all(|(k, clause)| {
                    let mut on = (0..graph.states() as u32).filter(|&v| visits & (1 << v) != 0);
                    let enabled = |v| clause.enabled.contains(&v);
                    let required = if clause.strong { on.any(enabled) } else { on.all(enabled) };
                    !required || takes & (1 << k) != 0
                });
                if fair {
                    return true;
                }
            }
            walks.push((t, visits, takes));
        }
    }
    false
}

fn lasso(graph: &Graph, start: u32, clauses: &[Clause<'_>]) -> bool {
    let mut stems = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(s) = stems.pop() {
        if seen.insert(s) {
            if fair_loop(graph, s, clauses) {
                return true;
            }
            stems.extend_from_slice(graph.successors(s));
        }
    }
    false
}

fn compare(graph: Graph, starts: &[u32], clauses: &[Clause<'_>]) -> Vec<bool> {
    let (plan, eval) = fixture(graph, clauses);
    let graph = &eval.graph;
    let seeds = progress_seeds(&plan, graph, &eval.values(), starts).unwrap();
    let check = Check::new(graph).with_fair_cycles(&seeds);
    for &s in starts {
        assert_eq!(
            check.admits_fair_suffix(s as usize),
            lasso(graph, s, clauses),
            "start {s}, successors {:?}, offsets {:?}, {clauses:?}",
            graph.succ,
            graph.start
        );
    }
    (0..graph.states()).map(|s| check.admits_fair_suffix(s)).collect()
}

#[test]
fn strong_fairness_leaves_only_idle_after_pruning() {
    let graph = || Graph::new(2, &[(0, 1), (1, 0)]);
    let weak = Clause { strong: false, enabled: &[1], taken: &[] };
    let strong = Clause { strong: true, ..weak };
    let starts = &[0, 1];
    assert_eq!(compare(graph(), starts, &[weak]), [true, true]);
    assert_eq!(compare(graph(), starts, &[strong]), [false, false]);

    // Testing progress before pruning accepts the changing 0 <-> 1 SCC.
    // Ordinary fairness then accepts idle at 0. Combining those answers
    // would admit both starts, though neither has a joint witness.
    let (plan, eval) = fixture(graph(), &[strong]);
    let values = eval.values();
    let search = PartSearch::new(&plan.predicates, 0, &values, starts);
    assert_eq!(search.candidates.len(), 1);
    assert!(search.product.inside(&search.candidates[0]).any(|(_, _, e)| e != STUTTER));
    let ordinary = plan.fair_cycle_seeds(&eval.graph, &values, starts).unwrap();
    assert_eq!(ordinary, [true, false]);
    let check = Check::new(&eval.graph).with_fair_cycles(&ordinary);
    assert!(check.admits_fair_suffix(0) && check.admits_fair_suffix(1));
}

#[test]
fn only_a_fair_original_terminal_can_idle() {
    let graph = Graph::new(4, &[(0, 0), (0, 1), (2, 3), (3, 3)]);
    let clause = Clause { strong: true, enabled: &[1], taken: &[] };
    // 0 can idle fairly but its exit leads to an unfair terminal.
    // The disconnected start 2 reaches the fair terminal 3.
    assert_eq!(compare(graph, &[2, 0, 1, 3], &[clause]), [false, false, true, true]);
}

#[test]
fn pruning_skips_fair_idle_before_a_surviving_changing_subcycle() {
    // Removing 1 splits the original SCC into idle 0 and 2 <-> 3.
    let graph = Graph::new(4, &[(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)]);
    let clause = Clause { strong: true, enabled: &[1], taken: &[] };
    assert_eq!(compare(graph, &[0, 1, 2, 3], &[clause]), [true; 4]);
}

#[test]
fn qualifying_components_must_be_reachable_from_a_start() {
    let graph = || Graph::new(3, &[(1, 2), (2, 1)]);
    let clause = Clause { strong: false, enabled: &[0], taken: &[] };
    assert_eq!(compare(graph(), &[0], &[clause]), [false; 3]);
    assert_eq!(compare(graph(), &[0, 2], &[clause]), [false, true, true]);
}

#[test]
fn the_closing_pair_counts_but_the_stem_does_not() {
    let graph = || Graph::new(3, &[(2, 1), (0, 1), (1, 2)]);
    let stem = Clause { strong: true, enabled: &[0, 1, 2], taken: &[(0, 1)] };
    let closing = Clause { taken: &[(2, 1)], ..stem };
    assert_eq!(compare(graph(), &[0], &[stem]), [false; 3]);
    assert!(fair_loop(&graph(), 1, &[closing]));
    assert_eq!(compare(graph(), &[0], &[closing]), [true; 3]);
}

#[test]
fn two_duties_can_require_a_repeated_visit_to_the_anchor() {
    let graph = Graph::new(3, &[(0, 1), (1, 0), (0, 2), (2, 0)]);
    let left = Clause { strong: true, enabled: &[0], taken: &[(0, 1)] };
    let right = Clause { strong: false, enabled: &[0, 1, 2], taken: &[(0, 2)] };
    assert_eq!(compare(graph, &[0, 1, 2], &[left, right]), [true; 3]);
}

#[test]
fn rejects_labels_from_another_graph_of_the_same_shape() {
    let graph = || Graph::new(2, &[(0, 1)]);
    let clause = Clause { strong: true, enabled: &[0], taken: &[(0, 1)] };
    let (plan, eval) = fixture(graph(), &[clause]);
    let error = progress_seeds(&plan, &graph(), &eval.values(), &[0]).unwrap_err();
    assert_eq!(error.kind, crate::rt::ErrorKind::Fairness);
}

#[test]
fn every_three_state_graph_and_single_action_labelling() {
    fn subsets<T: Copy>(items: &[T]) -> impl Iterator<Item = Vec<T>> + '_ {
        (0..1usize << items.len()).map(move |mask| {
            items
                .iter()
                .enumerate()
                .filter(|&(k, _)| mask & (1 << k) != 0)
                .map(|(_, &item)| item)
                .collect()
        })
    }

    let starts = [2, 0, 1];
    let pairs = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    for edges in subsets(&pairs) {
        compare(Graph::new(3, &edges), &starts, &[]);
        for enabled in subsets(&starts) {
            // An enabled action can have no admitted edge, but a taken
            // action must be enabled at its source.
            let possible: Vec<_> =
                edges.iter().copied().filter(|(s, _)| enabled.contains(s)).collect();
            for taken in subsets(&possible) {
                for strong in [false, true] {
                    let clause = Clause { strong, enabled: &enabled, taken: &taken };
                    compare(Graph::new(3, &edges), &starts, &[clause]);
                }
            }
        }
    }
}
