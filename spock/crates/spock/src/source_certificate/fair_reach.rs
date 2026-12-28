//! Compare the kernel's one fair-path question with the effective settings
//! and the engine's own answer. No search result is a proof.
use crate::source_certificate::{
    Disposition, Engine, Heard, Model, Place, Receipt, Reply, Word, spec_rank,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use spock_ir::{BranchFormula, BranchOp, Temporal};

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
enum Bound {
    #[serde(rename = "unbounded")]
    Unbounded,
    #[serde(rename = "within")]
    Within(u32),
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct Proof {
    property: Place,
    bound: Bound,
    strong: Vec<bool>,
    settings: Vec<(String, usize)>,
    holds: bool,
}

// None for another question, Some(None) for the unbounded question.
pub(super) fn bound(formula: &Temporal) -> Option<Option<u32>> {
    let Temporal::Branch(body) = formula else { return None };
    let BranchFormula::Paths(BranchOp::PossiblyFair(limit), goal) = body.as_ref() else {
        return None;
    };
    matches!(**goal, BranchFormula::State(_)).then_some(*limit)
}

pub(super) fn expected(
    graph: &Value,
    name: &str,
    read: &Model,
    heard: Option<&Heard>,
) -> Option<Proof> {
    let m = &read.program.model;
    let [property] = m.properties.as_slice() else { return None };
    let bound = bound(&property.formula)?.map_or(Bound::Unbounded, Bound::Within);
    let holds = match heard?.words.as_slice() {
        [Word::Holds] => true,
        [Word::Fails] => false,
        _ => return None,
    };
    if read.constrained()
        || read.reduced()
        || !read.requests.is_empty()
        || !read.listed().is_empty()
        || m.log.is_some()
        || m.inputs.is_some()
        || m.environment.is_some()
        || !m.hidden.is_empty()
        || !m.inductive.is_empty()
        || !m.rankings.is_empty()
        || m.view.is_some()
        || !m.covers.is_empty()
        || m.fairness.iter().any(|f| !f.binders.is_empty() || f.changes.is_some())
    {
        return None;
    }
    let slots = spec_rank::slots(graph["files"].as_array()?, name)?;
    let mut settings = Vec::new();
    let mut place = None;
    for (position, slot) in slots.iter().enumerate() {
        if spec_rank::state_entry(slot) {
            continue;
        }
        let key = slot["Set"]["key"]["text"].as_str()?;
        match key {
            "properties" => place = Some(Place { position, index: 0 }),
            "fairness" => {}
            "expect" if matches!(read.expect, spock_types::Expect::Property(_)) => {}
            _ => return None,
        }
        settings.push((key.to_owned(), position));
    }
    Some(Proof { property: place?, bound, strong: read.strengths(), settings, holds })
}

impl Proof {
    pub(super) fn attests(&self, reply: &Reply, receipt: &Receipt) -> anyhow::Result<()> {
        let omitted: Vec<_> =
            self.settings.iter().filter(|(name, _)| name == "expect").cloned().collect();
        let intact = match &reply.result {
            Disposition::VerifiedFull { engine: Engine::Induction, .. } => {
                self.holds && omitted.is_empty()
            }
            Disposition::VerifiedProjected { engine: Engine::Induction, scope, .. } => {
                self.holds
                    && !omitted.is_empty()
                    && scope.omitted == omitted
                    && scope.constraints.is_empty()
                    && scope.pending.is_empty()
            }
            Disposition::Refuted { engine: Engine::Induction, scope, failure, states, .. } => {
                !self.holds
                    && scope.omitted == omitted
                    && scope.constraints.is_empty()
                    && scope.pending.is_empty()
                    && *states == 1
                    && *failure == json!({"propertyFalse": self.property})
            }
            _ => false,
        };
        anyhow::ensure!(
            intact
                && receipt.invariants.is_none()
                && reply.attested.omissions.is_none()
                && reply.attested.continuation.is_none()
                && reply.attested.hidden.is_none()
                && reply.attested.inductive.is_none(),
            "fair reachability scope drift"
        );
        Ok(())
    }
}
