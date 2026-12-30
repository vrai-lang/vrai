//! Fair continuations of an arbitrary reachable state, not violations of an LTL property.
use super::*;

#[cfg(test)]
mod deadline;

/// The one-state automaton accepts every behavior (including an infinite stutter);
/// only the model's fairness restricts the suffix. FairValid in Branching.lean does
/// not add weak fairness to Next unless the model declares it.
pub(crate) struct Continuations {
    pub predicates: Plan,
}

impl Continuations {
    pub fn new(clauses: &[Fair], env: &mut Env) -> Result<Self, Error> {
        let mut planner = Planner::default();
        let fair = model_fairness(clauses, &mut planner, env)?;
        Ok(Self::from_instances(planner, fair))
    }

    fn from_instances(planner: Planner, fair: Vec<FairInstance>) -> Self {
        let automaton = Automaton {
            initial: vec![0],
            labels: vec![vec![]],
            next: vec![vec![0]],
            accepting: vec![],
        };
        let part = Part { name: "fair continuation".into(), automaton, fair };
        Self { predicates: planner.finish(vec![part]) }
    }

    /// One state on a fair walk per qualifying reachable SCC is enough: the branch
    /// checker closes these seeds backwards *before* intersecting with any target.
    pub fn cycle_seeds(
        &self,
        values: &Values,
        initial: &[u32],
        evaluate: impl FnOnce(Job) -> Result<(), Error>,
    ) -> Result<Vec<bool>, Error> {
        let search = PartSearch::new(&self.predicates, 0, values, initial);
        if let Some(job) = search.fairness() {
            evaluate(job)?;
        }
        Ok(Self::seeds(search, values.graph.states()))
    }

    fn seeds(mut search: PartSearch<'_>, states: usize) -> Vec<bool> {
        let mut seeds = vec![false; states];
        for component in std::mem::take(&mut search.candidates) {
            if let Some(cycle) = search.product.fair_component(component) {
                seeds[search.product.state(cycle.component[0]) as usize] = true;
            }
        }
        seeds
    }

    /// Past safety requires the action checks even off cycles. Register
    /// every instance for the full state/edge pass, including transient edges.
    pub fn for_past(clauses: &[Fair], env: &mut Env) -> Result<Self, Error> {
        let mut planner = Planner { formula: true, ..Planner::default() };
        let mut fair = Vec::new();
        for clause in clauses {
            let instances = model_fairness(std::slice::from_ref(clause), &mut planner, env)?;
            if instances.is_empty() {
                return Err(fairness_error("a fair past clause has no instances"));
            }
            fair.extend(instances);
        }
        if fair.is_empty() {
            return Err(fairness_error("missing fair past clauses"));
        }
        Ok(Self::from_instances(planner, fair))
    }

    pub fn fair_cycle_seeds(
        &self,
        graph: &Graph,
        values: &Values,
        initial: &[u32],
    ) -> Result<Vec<bool>, Error> {
        if !std::ptr::eq(graph, values.graph) {
            return Err(fairness_error("fairness labels belong to a different graph"));
        }
        Ok(Self::seeds(PartSearch::new(&self.predicates, 0, values, initial), graph.states()))
    }

    pub fn check_suffix(&self, values: &Values, end: u32) -> Result<(), Error> {
        let search = PartSearch::new(&self.predicates, 0, values, &[end]);
        let Some(lasso) = search.finish() else {
            return Err(fairness_error("no fair suffix from the failing state"));
        };
        let [part] = self.predicates.parts.as_slice() else {
            return Err(fairness_error("invalid continuation plan"));
        };
        if !valid_suffix(values, &part.fair, end, &lasso) {
            return Err(fairness_error("invalid fair continuation"));
        }
        Ok(())
    }
}

fn fairness_error(message: &str) -> Error {
    Error { kind: crate::rt::ErrorKind::Fairness, ..Error::new(message) }
}

/// Check the entire stem and closing pair in the original graph. Only
/// pairs on the loop count for fairness. A stutter never takes an action.
fn valid_suffix(values: &Values, fair: &[FairInstance], end: u32, lasso: &Lasso) -> bool {
    let graph = values.graph;
    let states = &lasso.states;
    let Some(&entry) = states.get(lasso.back_to) else { return false };
    if states.first() != Some(&end) || states.iter().any(|&s| s as usize >= graph.states()) {
        return false;
    }
    let mut cycle = Vec::new();
    for (i, &s) in states.iter().enumerate() {
        let t = states.get(i + 1).copied().unwrap_or(entry);
        let edge = if s == t {
            STUTTER
        } else {
            let Ok(k) = graph.successors(s).binary_search(&t) else { return false };
            (graph.edges(s).start + k) as u32
        };
        if i >= lasso.back_to {
            cycle.push((s, edge));
        }
    }
    !fair.is_empty()
        && fair.iter().all(|f| {
            let disabled = |&(s, _): &(u32, u32)| values.state(f.enabled, s) != f.enabled_positive;
            let idle =
                if f.strong { cycle.iter().all(disabled) } else { cycle.iter().any(disabled) };
            idle || cycle.iter().any(|&(s, e)| {
                e != STUTTER
                    && values.holds(Atom { step: true, pred: f.taken }, s, e) == f.taken_positive
            })
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cycle_discharges_every_clause_including_the_closing_pair() {
        let graph = Graph::new(3, &[(0, 1), (1, 2), (2, 1)]);
        let enabled = Bits::new(3);
        enabled.set_word(0, 0b011);
        let taken = Bits::new(3);
        taken.set_word(0, 1); // the stem alone cannot discharge strong fairness
        let labels = Values { graph: &graph, states: &[enabled], steps: &[taken] };
        let clause = |strong| FairInstance {
            strong,
            enabled: 0,
            enabled_positive: true,
            taken: 0,
            taken_positive: true,
        };
        let lasso = Lasso { name: "suffix".into(), states: vec![0, 1, 2], back_to: 1 };
        assert!(valid_suffix(&labels, &[clause(false)], 0, &lasso));
        let both = [clause(false), clause(true)];
        assert!(!valid_suffix(&labels, &both, 0, &lasso));
        labels.steps[0].set_word(0, 0b100);
        assert!(valid_suffix(&labels, &both, 0, &lasso));
        assert!(!valid_suffix(&labels, &both, 1, &lasso));
        assert!(!valid_suffix(&labels, &both, 0, &Lasso { back_to: 0, ..lasso }));
    }
}
