// Test export only. Frozen owns the decision before Captured::search consumes it.
use crate::certified_strict::search::{checker, failure, input::Frozen, reviewed_closure};
use crate::certified_strict::sha256;
use anyhow::{Context, Result, anyhow, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use spock_report::evidence::Digest;

#[derive(Serialize)]
pub(super) struct Source<'a> {
    pub graph: Value,
    pub model: &'a str,
    pub options: &'a [(String, String)],
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum Eligibility {
    Structural,
    GrammarExclusion,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Decision {
    pub eligibility: Eligibility,
    pub enabled: bool,
}

pub(super) struct Ticket {
    pub cover: bool,
    pub decision: Decision,
    binding: Digest,
}

impl Frozen {
    pub(super) fn source_input(&self) -> Source<'_> {
        let mut graph = self.inputs.graph.clone();
        graph.sort_all_objects();
        Source { graph, model: &self.selection.model, options: &self.call.options }
    }

    fn binding(&self) -> Result<Digest> {
        let seal = &self.checker.as_ref().context("missing sealed installation")?.seal;
        ensure!(self.pins.get("checker") == Some(seal), "wrong installation");
        let bytes = serde_json::to_vec(&(
            self.source_input(),
            &self.run,
            &self.pins,
            env!("PILLAR_MANIFEST"),
        ))?;
        sha256(&bytes).map_err(failure)
    }

    pub(super) fn prepare(
        &self,
        classify: impl FnOnce(Source<'_>) -> Result<Decision>,
    ) -> Result<()> {
        // A failed decision is final too. Never run another classifier on this capture.
        self.preflight
            .get_or_init(|| self.decide(classify))
            .as_ref()
            .map(|_| ())
            .map_err(|e| anyhow!("{e}"))
    }

    fn decide(&self, classify: impl FnOnce(Source<'_>) -> Result<Decision>) -> Result<Ticket> {
        let binding = self.binding()?;
        let decision = classify(self.source_input())?;
        let graph = self.graph_digest(&self.selection.entry)?;
        let cover = !decision.enabled
            || reviewed_closure(&self.selection.model, graph.as_str())
            || (self.selection.entry == "halt.spock"
                && self.selection.model == "halt"
                && self.checker.as_ref().is_some_and(|c| c.deadlock_replay)
                && graph.as_str() == checker::HALT_GRAPH);
        Ok(Ticket { cover, decision, binding })
    }

    pub(super) fn ticket(&self) -> Result<&Ticket> {
        self.preflight.get().context("missing preflight")?.as_ref().map_err(|e| anyhow!("{e}"))
    }

    pub(super) fn checked_ticket(&self) -> Result<&Ticket> {
        let ticket = self.ticket()?;
        ensure!(ticket.binding == self.binding()?, "stale preflight");
        let expected = if ticket.cover { None } else { Some("1") };
        ensure!(
            self.env.get("VRAI_CAPTURE_NO_COVER").map(String::as_str) == expected,
            "capture environment differs"
        );
        Ok(ticket)
    }
}
