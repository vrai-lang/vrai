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
    #[serde(skip)]
    Withheld,
    // Only the separately sealed selector can construct this case.
    #[serde(skip)]
    Scalar {
        delta: u32,
    },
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
    pub attempt: std::sync::OnceLock<()>,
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
        if let Some(provider) = option_env!("PILLAR_B1_SEAL") {
            let path = std::path::PathBuf::from(std::env::var("PILLAR_SCRATCH")?)
                .join("probe-manifest.json");
            ensure!(
                path.symlink_metadata()?.is_file()
                    && sha256(&std::fs::read(path)?).map_err(failure)?.as_str() == provider
                    && provider == env!("PILLAR_MANIFEST"),
                "private selector or provider changed"
            );
        }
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
        let scalar = matches!(decision.eligibility, Eligibility::Scalar { .. });
        let withheld = matches!(decision.eligibility, Eligibility::Withheld);
        ensure!(
            (scalar || withheld) == option_env!("PILLAR_B1_SEAL").is_some(),
            "wrong selector profile"
        );
        if let Eligibility::Scalar { delta } = decision.eligibility {
            ensure!(decision.enabled && delta <= 1, "invalid scalar layout");
        }
        let graph = self.graph_digest(&self.selection.entry)?;
        let cover = !withheld
            && (scalar
                || !decision.enabled
                || reviewed_closure(&self.selection.model, graph.as_str())
                || (self.selection.entry == "halt.spock"
                    && self.selection.model == "halt"
                    && self.checker.as_ref().is_some_and(|c| c.deadlock_replay)
                    && graph.as_str() == checker::HALT_GRAPH));
        Ok(Ticket { cover, decision, binding, attempt: Default::default() })
    }

    pub(super) fn ticket(&self) -> Result<&Ticket> {
        self.preflight.get().context("missing preflight")?.as_ref().map_err(|e| anyhow!("{e}"))
    }

    pub(super) fn scalar_replay(&self) -> Result<bool> {
        Ok(matches!(self.checked_ticket()?.decision.eligibility, Eligibility::Scalar { .. }))
    }

    pub(super) fn validate_binding(&self) -> Result<&Ticket> {
        let ticket = self.ticket()?;
        ensure!(ticket.binding == self.binding()?, "stale preflight");
        Ok(ticket)
    }

    pub(super) fn checked_ticket(&self) -> Result<&Ticket> {
        let ticket = self.validate_binding()?;
        let expected = if ticket.cover { None } else { Some("1") };
        ensure!(
            self.env.get("VRAI_CAPTURE_NO_COVER").map(String::as_str) == expected,
            "capture environment differs"
        );
        Ok(ticket)
    }
}
