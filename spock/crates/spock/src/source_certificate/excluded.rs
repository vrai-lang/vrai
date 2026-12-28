//! Only the last state of this counterexample is outside the admitted graph.
use crate::source_certificate::{Disposition, Engine, Model, Receipt, Reply, spec_rank};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Clone, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Proof {
    constraints: Vec<(String, usize)>,
    invariant: usize,
    trace: Vec<Value>,
}

pub(super) fn attests(reply: &Reply, receipt: &Receipt) -> anyhow::Result<()> {
    let Disposition::RefutedAtExcludedSuccessor {
        engine,
        scope,
        failure,
        states,
        excluded_successor: proof,
        ..
    } = &reply.result
    else {
        anyhow::ensure!(receipt.excluded_successor.is_none(), "unexpected excluded successor");
        return Ok(());
    };
    anyhow::ensure!(
        receipt.excluded_successor.as_ref() == Some(proof),
        "swapped excluded successor"
    );
    let a = &reply.attested;
    anyhow::ensure!(
        matches!(engine, Engine::Finite)
            && scope.pending.is_empty()
            && scope.omitted.is_empty()
            && !scope.constraints.is_empty()
            && scope.constraints == proof.constraints
            && *states >= 2
            && *states == proof.trace.len()
            && *failure == json!({"excludedInvariant":{"index":proof.invariant}})
            && receipt.invariants.is_none()
            && a.inductive.is_none()
            && a.hidden.is_none()
            && a.continuation.is_none()
            && a.omissions.is_none(),
        "excluded successor scope drift"
    );
    Ok(())
}

impl Proof {
    pub(super) fn agrees(&self, found: &Value, graph: &Value, read: &Model) -> anyhow::Result<()> {
        let trace = found["trace"].as_array().ok_or_else(|| anyhow::anyhow!("no engine trace"))?;
        let m = &read.program.model;
        let slots = graph["files"]
            .as_array()
            .and_then(|files| spec_rank::slots(files, &m.name))
            .ok_or_else(|| anyhow::anyhow!("excluded successor settings drift"))?;
        anyhow::ensure!(
            found["excluded_invariant"] == json!(self.invariant)
                && trace.iter().map(|entry| &entry["state"]).eq(&self.trace)
                && slots.iter().all(|entry| spec_rank::state_entry(entry)
                    || matches!(
                        entry["Set"]["key"]["text"].as_str(),
                        Some("constraints" | "step_constraints")
                    ))
                && spec_rank::constraints(&slots, m).as_ref() == Some(&self.constraints),
            "excluded successor drift"
        );
        Ok(())
    }
}
