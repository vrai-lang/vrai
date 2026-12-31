//! Experimental ordinary fair deadline on one complete, unreduced graph.
//! The CLI checks the original syntax before invoking the typed engine.

use crate::{
    Options, Outcome, State,
    branch::{
        Check,
        deadline::{Limits, Prefix, Stop, candidate},
    },
    live::{Continuations, Graph, Values},
    rt::Error,
};
use spock_ir::{BranchFormula as B, BranchOp as Op, FnId, Program, Temporal};

#[derive(Debug, PartialEq, Eq)]
pub enum Decision {
    Holds,
    Miss { history: Vec<State>, t: usize, far: usize },
    Unverified,
    Stopped(Outcome),
}

/// Only the typed part of the origin check. A hand-written equivalent tree
/// cannot establish which surface construct produced it.
pub fn query(program: &Program) -> Option<(FnId, FnId, u32)> {
    let Temporal::Branch(tree) = &program.model.properties.first()?.formula else { return None };
    let B::Paths(Op::Always(None), implication) = tree.as_ref() else { return None };
    let B::Implies(lhs, rhs) = implication.as_ref() else { return None };
    let B::Paths(Op::Inevitably(Some(k)), goal) = rhs.as_ref() else { return None };
    let (B::State(p), B::State(q)) = (lhs.as_ref(), goal.as_ref()) else { return None };
    (p != q).then_some((*p, *q, *k))
}

/// Requires a source-checked, single-model request. Never grades expectations.
pub fn check(program: &Program, options: &Options) -> Decision {
    crate::search::check_fair_deadline(program, options)
}

const LIMITS: Limits = Limits { work: 8_000_000, history: 1_000_000 };

pub(crate) struct CheckedGraph<'a> {
    pub graph: &'a Graph,
    pub initial: &'a [u32],
    pub atoms: &'a Values<'a>,
    pub fair: &'a Continuations,
    pub labels: &'a Values<'a>,
}

impl CheckedGraph<'_> {
    pub(crate) fn decide(
        &self,
        k: u32,
        trace: impl FnOnce(&[u32]) -> Result<Vec<State>, Error>,
    ) -> Result<Decision, Error> {
        let graph = self.graph;
        let answers =
            |id| (0..graph.states()).map(|s| self.atoms.state(id, s as u32)).collect::<Vec<_>>();
        let trigger = answers(0);
        let goal = answers(1);
        let ways = self.fair.progress_seeds(graph, self.labels, self.initial)?;
        let check = Check::new(graph).with_fair_cycles(&ways.seeds);
        let joint: Vec<_> = (0..graph.states()).map(|s| check.admits_fair_suffix(s)).collect();
        if joint.iter().all(|&yes| yes) && check.timely(&trigger, &goal, k) {
            ways.replay(None, LIMITS.work, LIMITS.history)?;
            return Ok(Decision::Holds);
        }
        let invalid = || Error::new("invalid deadline prefix");
        let Some(Prefix { states, t, n }) =
            candidate(graph, self.initial, &trigger, &goal, &joint, k, LIMITS).map_err(|stop| {
                match stop {
                    Stop::Invalid => invalid(),
                    Stop::Exhausted => Error::limit("deadline prefix budget exhausted"),
                }
            })?
        else {
            return Ok(Decision::Unverified);
        };
        let far = n.checked_sub(t).ok_or_else(invalid)?;
        let end = *states.last().ok_or_else(invalid)?;
        ways.replay(Some(end), LIMITS.work, LIMITS.history)?;
        let history = trace(&states)?;
        if history.len() != states.len()
            || t.checked_add(far).and_then(|x| x.checked_add(1)) != Some(history.len())
        {
            return Err(invalid());
        }
        // Replay can recover the destination fields without finding an action.
        for (edge, step) in states.windows(2).zip(history.iter().skip(1)) {
            if edge[0] != edge[1] && step.action.is_none() {
                return Err(invalid());
            }
        }
        Ok(Decision::Miss { history, t, far })
    }
}

#[cfg(test)]
#[path = "fair_deadline_tests.rs"]
mod tests;
