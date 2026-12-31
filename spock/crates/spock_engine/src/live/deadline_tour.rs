//! A fair continuation can stutter forever even where a changing step is available.
//! Here the same closed walk must witness both fairness and progress.
use crate::live::{
    Atom, FairCycle, FairInstance, Graph, Product, STUTTER, Values, reconstruct_walk,
};
use std::collections::{HashMap, VecDeque};

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Stop {
    Refused,
    Exhausted,
}

#[derive(Clone, Copy)]
pub(super) struct Budget {
    pub(super) work: usize,
    pub(super) pairs: usize,
}

impl Budget {
    // Charge scans (including replays), BFS arcs and reconstruction before doing the work.
    pub(super) fn spend(&mut self, units: usize) -> Result<(), Stop> {
        self.work = self.work.checked_sub(units).ok_or(Stop::Exhausted)?;
        Ok(())
    }

    pub(super) fn extend(&mut self, pairs: usize) -> Result<(), Stop> {
        self.pairs = self.pairs.checked_sub(pairs).ok_or(Stop::Exhausted)?;
        self.spend(pairs)
    }
}

fn enabled(values: &Values, f: &FairInstance, s: u32) -> bool {
    values.state(f.enabled, s) == f.enabled_positive
}

fn taken(values: &Values, f: &FairInstance, s: u32, e: u32) -> bool {
    e != STUTTER && values.holds(Atom { step: true, pred: f.taken }, s, e) == f.taken_positive
}

// Resolve the pair afresh, without trusting a product edge number.
fn edge(graph: &Graph, s: u32, t: u32) -> Result<u32, Stop> {
    if s == t {
        return Ok(STUTTER);
    }
    let index = graph.successors(s).binary_search(&t).map_err(|_| Stop::Refused)?;
    Ok((graph.edges(s).start + index) as u32)
}

fn satisfied(
    values: &Values,
    f: &FairInstance,
    states: &[u32],
    budget: &mut Budget,
) -> Result<bool, Stop> {
    budget.spend(states.len())?;
    let disabled = |&s: &u32| !enabled(values, f, s);
    let idle = if f.strong { states.iter().all(disabled) } else { states.iter().any(disabled) };
    if idle {
        return Ok(true);
    }
    for pair in states.windows(2) {
        if taken(values, f, pair[0], edge(values.graph, pair[0], pair[1])?) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn replay(
    values: &Values,
    fair: &[FairInstance],
    entry: u32,
    states: &[u32],
    budget: &mut Budget,
) -> Result<(), Stop> {
    budget.spend(states.len())?;
    let graph = values.graph;
    if states.len() < 2
        || states.first() != Some(&entry)
        || states.last() != Some(&entry)
        || states.iter().any(|&s| s as usize >= graph.states())
    {
        return Err(Stop::Refused);
    }
    let mut changed = false;
    for pair in states.windows(2) {
        changed |= edge(graph, pair[0], pair[1])? != STUTTER;
    }
    if !changed && !graph.successors(entry).is_empty() {
        return Err(Stop::Refused);
    }
    for f in fair {
        if !satisfied(values, f, states, budget)? {
            return Err(Stop::Refused);
        }
    }
    Ok(())
}

struct Walk<'a, 'v> {
    product: &'a Product<'v>,
    component: &'a [u32],
    at: u32,
    states: Vec<u32>,
    budget: Budget,
}

impl Walk<'_, '_> {
    // Like Product::walk_to_edge, but a missing witness is a refusal. Track depth so
    // even the temporary reconstructed path fits the remaining output allowance.
    fn seek(&mut self, accepts: impl Fn(u32, u32, u32) -> bool) -> Result<(), Stop> {
        let p = self.product;
        let mut parent = HashMap::from([(self.at, (self.at, STUTTER))]);
        let mut queue = VecDeque::from([(self.at, 0usize)]);
        while let Some((n, depth)) = queue.pop_front() {
            for (m, e) in p.successors(n) {
                self.budget.spend(1)?;
                if self.component.binary_search(&m).is_err() {
                    continue;
                }
                if accepts(p.state(n), p.state(m), e) {
                    self.budget.extend(depth + 1)?;
                    let (nodes, _) = reconstruct_walk(self.at, n, &parent);
                    self.states.extend(nodes.into_iter().map(|node| p.state(node)));
                    self.states.push(p.state(m));
                    self.at = m;
                    return Ok(());
                }
                if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(m) {
                    slot.insert((n, e));
                    queue.push_back((m, depth + 1));
                }
            }
        }
        Err(Stop::Refused)
    }

    fn close(&mut self) -> Result<(), Stop> {
        let start = self.states[0];
        if self.product.state(self.at) != start {
            self.seek(|_, t, _| t == start)?;
        }
        Ok(())
    }
}

/// Consume a sorted, reachable FairCycle from visit_fair on the one-state continuation
/// product. Entry is a product node. The result uses graph states, including the final
/// return to the entry, so a caller need not infer which occurrence closes the loop.
pub(super) fn tour(
    p: &Product,
    cycle: &FairCycle,
    entry: u32,
    budget: &mut Budget,
) -> Result<Vec<u32>, Stop> {
    let component = &cycle.component;
    budget.spend(component.len())?;
    if component.binary_search(&entry).is_err()
        || component.iter().any(|&n| p.expanded.get(n as usize) != Some(&true))
    {
        return Err(Stop::Refused);
    }
    let start = p.state(entry);
    let mut walk = Walk { product: p, component, at: entry, states: vec![start], budget: *budget };
    if component.len() == 1 {
        if !p.graph.successors(start).is_empty() {
            return Err(Stop::Refused);
        }
        walk.budget.extend(1)?;
        walk.states.push(start);
    } else {
        walk.seek(|s, t, _| s != t)?;
        for f in p.fair {
            walk.budget.spend(1)?;
            if !f.strong && !satisfied(p.values, f, &walk.states, &mut walk.budget)? {
                walk.seek(|s, t, e| !enabled(p.values, f, t) || taken(p.values, f, s, e))?;
            }
        }
        walk.close()?;

        // Each detour permanently discharges one strong duty but can enable an earlier one.
        loop {
            let mut extended = false;
            for f in p.fair {
                walk.budget.spend(1)?;
                if f.strong && !satisfied(p.values, f, &walk.states, &mut walk.budget)? {
                    walk.seek(|s, _, e| taken(p.values, f, s, e))?;
                    walk.close()?;
                    extended = true;
                }
            }
            if !extended {
                break;
            }
        }
    }
    replay(p.values, p.fair, start, &walk.states, &mut walk.budget)?;
    *budget = walk.budget;
    Ok(walk.states)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::live::*;
    const ENOUGH: Budget = Budget { work: 10000, pairs: 64 };

    fn run_tour(
        p: &Product,
        cycle: &FairCycle,
        entry: u32,
        mut budget: Budget,
    ) -> Result<Vec<u32>, Stop> {
        tour(p, cycle, entry, &mut budget)
    }

    struct Duty<'a> {
        strong: bool,
        action: &'a [(u32, u32)],
    }

    // For these small models, an action is enabled exactly at the sources of its changing
    // edges. Keep the raw pairs for the oracle, independently of the packed graph order.
    fn with_product<R>(
        graph: &Graph,
        duties: &[Duty],
        start: u32,
        check: impl FnOnce(&Product, u32, Option<&FairCycle>) -> R,
    ) -> R {
        assert!(graph.states() <= 64 && graph.succ.len() <= 64);
        let mut states = Vec::new();
        let mut steps = Vec::new();
        let mut fair = Vec::new();
        for (i, duty) in duties.iter().enumerate() {
            let enabled = Bits::new(graph.states());
            let taken = Bits::new(graph.succ.len());
            for &(s, t) in duty.action {
                let index = graph.steps(s).find(|&(m, _)| m == t).unwrap().1;
                enabled.set_word(0, 1 << s);
                taken.set_word(0, 1 << index);
            }
            states.push(enabled);
            steps.push(taken);
            fair.push(FairInstance {
                strong: duty.strong,
                enabled: i as u32,
                enabled_positive: true,
                taken: i as u32,
                taken_positive: true,
            });
        }
        let values = Values { graph, states: &states, steps: &steps };
        let automaton = Automaton {
            initial: vec![0],
            labels: vec![vec![]],
            next: vec![vec![0]],
            accepting: vec![],
        };
        let mut p = Product::new(&values, &automaton, &fair);
        let roots = p.roots(&[start]);
        let entry = roots[0];
        let mut found = None;
        for component in p.candidates(&roots) {
            if component.contains(&entry) {
                p.visit_fair(component, &mut |cycle| {
                    if cycle.component.contains(&entry) {
                        found = Some(cycle);
                        true
                    } else {
                        false
                    }
                });
            }
        }
        check(&p, entry, found.as_ref())
    }

    fn construct(graph: &Graph, duties: &[Duty], start: u32) -> Result<Vec<u32>, Stop> {
        with_product(graph, duties, start, |p, entry, cycle| {
            run_tour(p, cycle.ok_or(Stop::Refused)?, entry, ENOUGH)
        })
    }

    #[test]
    fn shortest_fair_idle_misses_a_tour_whose_closing_edge_takes_the_action() {
        let graph = Graph::new(2, &[(0, 1), (1, 0)]);
        let duty = Duty { strong: true, action: &[(0, 1)] };
        with_product(&graph, &[duty], 1, |p, entry, cycle| {
            let cycle = cycle.unwrap();
            assert_eq!(p.lasso(&[entry], &cycle.component), (vec![1], 0));
            assert_eq!(run_tour(p, cycle, entry, ENOUGH), Ok(vec![1, 0, 1]));
        });
    }

    #[test]
    fn forced_change_enables_a_detour_that_enables_an_earlier_strong_duty() {
        let graph = Graph::new(4, &[(0, 1), (1, 0), (1, 2), (2, 0), (2, 3), (3, 0)]);
        let duties =
            [Duty { strong: true, action: &[(2, 3)] }, Duty { strong: true, action: &[(1, 2)] }];
        let states = construct(&graph, &duties, 0).unwrap();
        assert!(states.windows(2).any(|pair| pair == [1, 2]));
        assert!(states.windows(2).any(|pair| pair == [2, 3]));
        assert_eq!(states.last(), Some(&0));
    }

    #[test]
    fn weak_duty_needs_a_disabled_detour_when_its_actions_leave_the_component() {
        let graph = Graph::new(4, &[(0, 1), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0)]);
        let duty = Duty { strong: false, action: &[(0, 3), (1, 3)] };
        assert_eq!(construct(&graph, &[duty], 0), Ok(vec![0, 1, 2, 0]));
    }

    #[test]
    fn two_required_actions_need_two_visits_to_the_anchor() {
        let graph = Graph::new(3, &[(0, 1), (1, 0), (0, 2), (2, 0)]);
        let duties =
            [Duty { strong: true, action: &[(0, 1)] }, Duty { strong: true, action: &[(0, 2)] }];
        assert_eq!(construct(&graph, &duties, 0), Ok(vec![0, 1, 0, 2, 0]));
    }

    #[test]
    fn after_pruning_weak_allows_the_remaining_change_but_strong_removes_it() {
        let graph = Graph::new(4, &[(0, 1), (1, 0), (1, 2), (2, 1), (2, 3)]);
        for strong in [false, true] {
            let duties =
                [Duty { strong: true, action: &[(2, 3)] }, Duty { strong, action: &[(1, 2)] }];
            with_product(&graph, &duties, 0, |p, entry, cycle| {
                let cycle = cycle.unwrap();
                assert_eq!(cycle.component.len(), if strong { 1 } else { 2 });
                let expected = if strong { Err(Stop::Refused) } else { Ok(vec![0, 1, 0]) };
                assert_eq!(run_tour(p, cycle, entry, ENOUGH), expected);
            });
        }
    }

    #[test]
    fn fair_idle_and_unfair_progress_cannot_be_combined() {
        let graph = Graph::new(3, &[(0, 1), (1, 0), (1, 2)]);
        let duty = Duty { strong: true, action: &[(1, 2)] };
        with_product(&graph, &[duty], 0, |p, entry, cycle| {
            let cycle = cycle.unwrap();
            assert_eq!(p.lasso(&[entry], &cycle.component), (vec![0], 0));
            assert_eq!(run_tour(p, cycle, entry, ENOUGH), Err(Stop::Refused));
            let mut budget = ENOUGH;
            assert_eq!(replay(p.values, p.fair, 0, &[0, 1, 0], &mut budget), Err(Stop::Refused));
            // Even an unpruned input with a missing internal witness must not panic.
            let stale = FairCycle { component: vec![entry, p.id(1, 0)] };
            assert_eq!(run_tour(p, &stale, entry, ENOUGH), Err(Stop::Refused));
        });
    }

    #[test]
    fn only_a_genuine_terminal_can_park() {
        let graph = Graph::new(2, &[(0, 1), (1, 1)]);
        assert_eq!(construct(&graph, &[], 0), Err(Stop::Refused));
        assert_eq!(construct(&graph, &[], 1), Ok(vec![1, 1]));
    }

    #[test]
    fn replay_rejects_a_missing_or_illegal_closing_pair() {
        let graph = Graph::new(3, &[(0, 1), (1, 2), (2, 0)]);
        let values = Values { graph: &graph, states: &[], steps: &[] };
        let mut budget = ENOUGH;
        for states in [&[0, 1, 2][..], &[0, 1, 0], &[0, 3, 0], &[0, 0], &[0]] {
            assert_eq!(replay(&values, &[], 0, states, &mut budget), Err(Stop::Refused));
        }
        assert_eq!(replay(&values, &[], 0, &[0, 1, 2, 0], &mut budget), Ok(()));
    }

    #[test]
    fn exhaustion_is_distinct_from_refusal_and_includes_the_return_path() {
        let graph = Graph::new(3, &[(0, 1), (1, 2), (2, 0)]);
        with_product(&graph, &[], 0, |p, entry, cycle| {
            let cycle = cycle.unwrap();
            assert_eq!(run_tour(p, cycle, NONE, ENOUGH), Err(Stop::Refused));
            for budget in [Budget { work: 4, ..ENOUGH }, Budget { pairs: 2, ..ENOUGH }] {
                assert_eq!(run_tour(p, cycle, entry, budget), Err(Stop::Exhausted));
            }
            let exact = Budget { pairs: 3, ..ENOUGH };
            assert_eq!(run_tour(p, cycle, entry, exact), Ok(vec![0, 1, 2, 0]));
        });
    }

    // Direct closed-walk oracle. It knows only graph adjacency and the original action
    // pairs, not SCCs, product nodes, bit indices, pruning or the constructor's replay.
    fn accepts(graph: &Graph, duty: &Duty, path: &[u32]) -> bool {
        let enabled = |s: &u32| duty.action.iter().any(|(source, _)| source == s);
        let required =
            if duty.strong { path.iter().any(enabled) } else { path.iter().all(enabled) };
        let taken = path.windows(2).any(|pair| duty.action.contains(&(pair[0], pair[1])));
        path.len() >= 2
            && path.first() == path.last()
            && path
                .windows(2)
                .all(|pair| graph.successors(pair[0]).contains(&pair[1]) || pair[0] == pair[1])
            && (graph.successors(path[0]).is_empty()
                || path.windows(2).any(|pair| pair[0] != pair[1]))
            && (!required || taken)
    }

    fn exists(graph: &Graph, duty: &Duty, path: &mut Vec<u32>) -> bool {
        if accepts(graph, duty, path) {
            return true;
        }
        // With one duty, route to a taking edge or disabled state and back by simple
        // paths, or use a simple cycle through the entry avoiding enabled states.
        // Stutters can be erased except at a terminal.
        if path.len() > 2 * graph.states() {
            return false;
        }
        let at = *path.last().unwrap();
        if graph.successors(at).is_empty() {
            return at == path[0] && accepts(graph, duty, &[at, at]);
        }
        graph.successors(at).iter().any(|&next| {
            path.push(next);
            let found = exists(graph, duty, path);
            path.pop();
            found
        })
    }

    #[test]
    fn every_three_state_graph_and_action_matches_closed_walk_enumeration() {
        // Each directed changing edge is absent, ordinary, or takes the action.
        for mut code in 0..3usize.pow(6) {
            let mut edges = Vec::new();
            let mut action = Vec::new();
            for pair in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
                if !code.is_multiple_of(3) {
                    edges.push(pair);
                }
                if code % 3 == 2 {
                    action.push(pair);
                }
                code /= 3;
            }
            let graph = Graph::new(3, &edges);
            for strong in [false, true] {
                let duty = Duty { strong, action: &action };
                for start in 0..3 {
                    let expected = exists(&graph, &duty, &mut vec![start]);
                    let result = construct(&graph, std::slice::from_ref(&duty), start);
                    let valid = match &result {
                        Ok(path) => {
                            expected && path.first() == Some(&start) && accepts(&graph, &duty, path)
                        }
                        Err(Stop::Refused) => !expected,
                        Err(Stop::Exhausted) => false,
                    };
                    assert!(
                        valid,
                        "{edges:?} {action:?} strong={strong} start={start} expected={expected} {result:?}"
                    );
                }
            }
        }
    }
}
