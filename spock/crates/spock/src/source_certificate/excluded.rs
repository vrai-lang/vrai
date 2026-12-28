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
        anyhow::ensure!(
            found["excluded_invariant"] == json!(self.invariant)
                && trace.iter().map(|entry| &entry["state"]).eq(&self.trace)
                && spec_rank::constraints(graph, &read.program.model).as_ref()
                    == Some(&self.constraints),
            "excluded successor drift"
        );
        Ok(())
    }
}
