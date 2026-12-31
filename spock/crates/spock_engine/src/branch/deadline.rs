//! Candidate prefixes only. The caller supplies the joint fair, progressing
//! continuation mask. Nothing here constructs or checks that continuation.

use std::collections::HashSet;

use crate::live::Graph;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Prefix {
    pub(crate) states: Vec<u32>,
    pub(crate) t: usize,
    pub(crate) n: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    Invalid,
    Exhausted,
}

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    pub(crate) work: usize,
    pub(crate) history: usize,
}

#[derive(Clone, Copy)]
struct Node {
    state: u32,
    // None keeps looking for triggers, even past a goal or a previous trigger.
    elapsed: Option<usize>,
    parent: Option<usize>,
    n: usize,
}

fn prefix(queue: &[Node], mut node: Node, elapsed: usize) -> Prefix {
    let n = node.n;
    let mut states = Vec::with_capacity(n + 1);
    states.push(node.state);
    while let Some(parent) = node.parent {
        node = queue[parent];
        states.push(node.state);
    }
    states.reverse();
    Prefix { states, t: n - elapsed, n }
}

/// Charge each start and each outgoing edge inspected, including duplicates
/// and rejected choices. Each edge enqueues at most two nodes. The first visit
/// to (state, elapsed) has a shortest stem and all the same possible suffixes.
pub(crate) fn candidate(
    graph: &Graph,
    starts: &[u32],
    trigger: &[bool],
    goal: &[bool],
    joint: &[bool],
    k: u32,
    limits: Limits,
) -> Result<Option<Prefix>, Stop> {
    if starts.is_empty() || [trigger, goal, joint].iter().any(|p| p.len() != graph.states()) {
        return Err(Stop::Invalid);
    }
    let mut work = limits.work.checked_sub(starts.len()).ok_or(Stop::Exhausted)?;
    if limits.history == 0 {
        return Err(Stop::Exhausted);
    }
    let mut queue = Vec::new();
    let mut seen = HashSet::new();
    for &state in starts {
        if state as usize >= graph.states() {
            return Err(Stop::Invalid);
        }
        if seen.insert((state, None)) {
            queue.push(Node { state, elapsed: None, parent: None, n: 0 });
        }
    }

    let mut truncated = false;
    let mut head = 0;
    while let Some(&node) = queue.get(head) {
        let parent = Some(head);
        head += 1;
        let i = node.state as usize;
        // Graph removes idle edges. Test terminality before any filtering.
        let successors = graph.successors(node.state);
        let elapsed = node.elapsed.or_else(|| trigger[i].then_some(0));
        let crossed = elapsed.is_some_and(|d| d > k as usize);
        if let Some(d) = elapsed
            && (crossed || (successors.is_empty() && !goal[i]))
            && joint[i]
        {
            return Ok(Some(prefix(&queue, node, d)));
        }
        // Even an ineligible crossing ends this attempt. A goal exactly at k
        // answers it, but must not block the search for a later trigger.
        if crossed || (node.elapsed.is_some() && goal[i]) || successors.is_empty() {
            continue;
        }
        let n = node.n + 1;
        if n == limits.history {
            truncated = true;
            continue;
        }
        work = work.checked_sub(successors.len()).ok_or(Stop::Exhausted)?;
        for &state in successors {
            if state as usize >= graph.states() {
                return Err(Stop::Invalid);
            }
            if node.elapsed.is_none() && seen.insert((state, None)) {
                queue.push(Node { state, elapsed: None, parent, n });
            }
            if let Some(d) = elapsed
                && !goal[i]
                && seen.insert((state, Some(d + 1)))
            {
                // d <= node.n, so d + 1 fits even at the largest deadline.
                queue.push(Node { state, elapsed: Some(d + 1), parent, n });
            }
        }
    }
    if truncated { Err(Stop::Exhausted) } else { Ok(None) }
}

#[cfg(test)]
mod tests {
    use super::*;
    const LIMITS: Limits = Limits { work: 128, history: 16 };

    #[test]
    fn only_the_first_change_beyond_the_deadline_can_hit_the_goal() {
        let ask = |edges: &[(u32, u32)], k| {
            candidate(
                &Graph::new(3, edges),
                &[0],
                &[true, false, false],
                &[false, false, true],
                &[true; 3],
                k,
                LIMITS,
            )
            .unwrap()
        };
        let direct = [(0, 0), (0, 2)];
        assert_eq!(ask(&direct, 0), Some(Prefix { states: vec![0, 2], t: 0, n: 1 }));
        assert_eq!(ask(&direct, 1), None);
        let both = [(0, 2), (0, 1), (1, 1), (1, 2)];
        assert_eq!(ask(&both, 1), Some(Prefix { states: vec![0, 1, 2], t: 0, n: 2 }));
        assert_eq!(ask(&both, 2), None);
    }

    #[test]
    fn later_trigger_returns_to_an_earlier_state_from_the_second_start() {
        // The trigger at 2 crosses at 3, which lacks the required continuation.
        // The overlapping trigger at 3 crosses back at 2.
        let graph = Graph::new(4, &[(1, 2), (2, 3), (3, 2)]);
        let found = candidate(
            &graph,
            &[0, 1],
            &[false, false, true, true],
            &[false; 4],
            &[false, false, true, false],
            4,
            LIMITS,
        );
        assert_eq!(found, Ok(Some(Prefix { states: vec![1, 2, 3, 2, 3, 2, 3, 2], t: 2, n: 7 })));
    }

    #[test]
    fn ineligible_crossing_cannot_be_extended_or_hide_an_alternative() {
        let ask = |edges: &[(u32, u32)]| {
            candidate(
                &Graph::new(4, edges),
                &[0],
                &[true, false, false, false],
                &[false; 4],
                &[false, false, true, true],
                0,
                LIMITS,
            )
            .unwrap()
        };
        assert_eq!(ask(&[(0, 1), (1, 3)]), None);
        for edges in [[(0, 1), (0, 2), (1, 1)], [(1, 1), (0, 2), (0, 1)]] {
            assert_eq!(ask(&edges), Some(Prefix { states: vec![0, 2], t: 0, n: 1 }));
        }
    }

    #[test]
    fn only_an_original_goal_free_eligible_terminal_can_end_early() {
        let idle = Graph::new(1, &[(0, 0)]);
        let ask = |goal, joint| {
            candidate(&idle, &[0], &[true], &[goal], &[joint], u32::MAX, LIMITS).unwrap()
        };
        assert_eq!(ask(false, true), Some(Prefix { states: vec![0], t: 0, n: 0 }));
        assert_eq!(ask(true, true), None);
        assert_eq!(ask(false, false), None);

        let graph = Graph::new(2, &[(0, 0), (0, 1)]);
        let ask = |joint: &[bool]| {
            candidate(&graph, &[0], &[true, false], &[false; 2], joint, 1, LIMITS).unwrap()
        };
        assert_eq!(ask(&[true, false]), None);
        assert_eq!(ask(&[false, true]), Some(Prefix { states: vec![0, 1], t: 0, n: 1 }));
    }

    #[test]
    fn reject_bad_labels_and_starts_even_after_a_valid_start() {
        let graph = Graph::new(1, &[]);
        let ask = |starts: &[u32], trigger: &[bool], goal: &[bool], joint: &[bool]| {
            candidate(&graph, starts, trigger, goal, joint, 0, LIMITS)
        };
        assert_eq!(ask(&[0], &[true], &[false], &[]), Err(Stop::Invalid));
        assert_eq!(ask(&[0], &[], &[false], &[true]), Err(Stop::Invalid));
        assert_eq!(ask(&[0], &[true], &[false; 2], &[true]), Err(Stop::Invalid));
        assert_eq!(ask(&[0, 1], &[true], &[false], &[true]), Err(Stop::Invalid));
        assert_eq!(ask(&[], &[true], &[false], &[true]), Err(Stop::Invalid));
    }

    #[test]
    fn bound_work_and_history_independently_of_the_deadline() {
        let graph = Graph::new(2, &[(0, 1), (1, 0)]);
        let ask = |k, work, history| {
            candidate(
                &graph,
                &[0],
                &[true, false],
                &[false; 2],
                &[true; 2],
                k,
                Limits { work, history },
            )
        };
        assert_eq!(ask(0, 0, 2), Err(Stop::Exhausted));
        assert_eq!(ask(0, 8, 0), Err(Stop::Exhausted));
        assert_eq!(ask(1, 8, 2), Err(Stop::Exhausted));
        assert_eq!(ask(1, 8, 3), Ok(Some(Prefix { states: vec![0, 1, 0], t: 0, n: 2 })));
        assert_eq!(ask(u32::MAX, 8, usize::MAX), Err(Stop::Exhausted));
        assert_eq!(ask(u32::MAX, usize::MAX, 8), Err(Stop::Exhausted));

        let wide = Graph::new(3, &[(0, 1), (0, 2)]);
        assert_eq!(
            candidate(
                &wide,
                &[0],
                &[true; 3],
                &[false; 3],
                &[true; 3],
                0,
                Limits { work: 2, history: 2 },
            ),
            Err(Stop::Exhausted)
        );
    }

    // Enumerate raw walks independently of Graph and the search queue. A simple
    // stem reaches any trigger in at most two changes on three states. From there
    // at most three more changes suffice for the deadlines 0, 1 and 2 below.
    fn walks(edges: &[(u32, u32)], path: &mut Vec<u32>, out: &mut Vec<(Vec<u32>, bool)>) {
        let state = *path.last().unwrap();
        let mut terminal = true;
        for &(from, to) in edges {
            if from == state && to != state {
                terminal = false;
                if path.len() < 6 {
                    path.push(to);
                    walks(edges, path, out);
                    path.pop();
                }
            }
        }
        out.push((path.clone(), terminal));
    }

    #[test]
    fn compare_complete_prefixes_on_every_three_state_graph_and_labelling() {
        let pairs = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
        let labels = |bits: usize| [bits & 1 != 0, bits & 2 != 0, bits & 4 != 0];
        for mask in 0..64 {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, &edge)| edge)
                .collect();
            let graph = Graph::new(3, &edges);
            for starts in [&[0][..], &[1, 2]] {
                let mut paths = Vec::new();
                for &start in starts {
                    walks(&edges, &mut vec![start], &mut paths);
                }
                for bits in 0..512 {
                    let trigger = labels(bits);
                    let goal = labels(bits >> 3);
                    let joint = labels(bits >> 6);
                    for (k, crossing) in [(0, 1), (1, 2), (2, 3)] {
                        let found =
                            candidate(&graph, starts, &trigger, &goal, &joint, k, LIMITS).unwrap();
                        let mut exists = false;
                        let mut reproduced = false;
                        for (path, terminal) in &paths {
                            let n = path.len() - 1;
                            if !joint[path[n] as usize] {
                                continue;
                            }
                            for t in 0..=n {
                                let cut = n - t == crossing || (*terminal && n - t < crossing);
                                let hit =
                                    path[t..].iter().take(crossing).any(|&s| goal[s as usize]);
                                if !trigger[path[t] as usize] || !cut || hit {
                                    continue;
                                }
                                exists = true;
                                reproduced |= found
                                    .as_ref()
                                    .is_some_and(|p| p.states == *path && p.t == t && p.n == n);
                            }
                        }
                        assert!(
                            found.is_some() == exists && (!exists || reproduced),
                            "edges {edges:?}, starts {starts:?}, labels {bits}, k {k}, got {found:?}"
                        );
                    }
                }
            }
        }
    }
}
