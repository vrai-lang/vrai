//! Non-issuing scratch module, linked only into a temporary copy of packet::tests.
mod controls;
use super::*;
use crate::certified_strict::search::checker::Answer;
use crate::certified_strict::search::ticket::{Decision, Eligibility, Source};
use serde::Deserialize;
use spock_report::evidence::Origin;

#[derive(Debug, Copy, Clone, PartialEq, Eq, Serialize, Deserialize)]
enum Issuer {
    #[serde(rename = "vrai.b0-source/1")]
    Source,
    #[serde(rename = "vrai.recording/1")]
    Recording,
    #[serde(rename = "vrai.deadlock/1")]
    Blocked,
}

#[derive(Serialize)]
struct Shipment<'a> {
    contract: Issuer,
    #[serde(flatten)]
    body: Packet<'a>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    schema: String,
    contract: Issuer,
    input: Digest,
    run: String,
    model: String,
    result: Answer,
}

struct Process {
    issuer: Issuer,
    exit: i32,
    digest: Digest,
    bytes: Vec<u8>,
}

struct Plan<'a> {
    parent: &'a Captured,
    expected: Issuer,
    original: Digest,
}

impl<'a> Plan<'a> {
    fn select(parent: &'a Captured) -> Result<Self> {
        let f = &parent.frozen;
        f.recheck()?;
        let ticket = f.checked_ticket()?;
        let program = &f.inputs.program;
        ensure!(
            parent.observed.identity.run == f.run
                && parent.observed.identity.model == f.selection.model
                && parent.observed.identity.entry == f.selection.entry
                && program.model.deadlock == ticket.decision.enabled
                && digest(&serde_json::to_value(program)?)? == parent.observed.executed_ir,
            "observation differs from retained execution"
        );
        ensure!(!has_continuation(program), "#608");
        ensure!(program.model.refinements.is_empty(), "refinement capture");
        let expected = match (
            &parent.observed.report.outcome,
            program.model.deadlock,
            parent.output.status.code(),
        ) {
            (Outcome::Deadlock { .. }, true, Some(11)) if parent.permits_deadlock_replay() => {
                Issuer::Blocked
            }
            (Outcome::Ok, false, Some(0)) if ticket.cover => match ticket.decision.eligibility {
                Eligibility::Structural => Issuer::Source,
                Eligibility::GrammarExclusion => Issuer::Recording,
            },
            (Outcome::InvariantViolated { .. }, false, Some(12))
                if ticket.decision.eligibility == Eligibility::Structural =>
            {
                Issuer::Source
            }
            _ => bail!("no eligible provider"),
        };
        // Keep the production payload check separate from the /3 envelope digest.
        let original = parent.stage()?.check(parent)?;
        Ok(Self { parent, expected, original })
    }

    fn shipment(&self) -> Result<Shipment<'_>> {
        let mut body = self.parent.packet()?;
        body.schema = "vrai.rust-search/3";
        Ok(Shipment { contract: self.expected, body })
    }

    fn check_packet(&self, bytes: &[u8]) -> Result<Digest> {
        ensure!(serde_json::to_vec(&self.shipment()?)? == bytes, "packet differs from assignment");
        sha256(bytes).map_err(failure)
    }

    fn check_reply(&self, input: &Digest, process: &Process) -> Result<Answer> {
        ensure!(process.exit == 0, "provider failed");
        ensure!(process.issuer == self.expected, "wrong provider");
        ensure!(sha256(&process.bytes).map_err(failure)? == process.digest, "reply bytes changed");
        decode(&process.bytes)?;
        // Decode the original text so -0 cannot normalize into an unsigned field.
        let reply: Reply = serde_json::from_slice(&process.bytes)?;
        let f = &self.parent.frozen;
        ensure!(
            reply.schema == "vrai.rust-search-claim/3"
                && reply.contract == self.expected
                && &reply.input == input
                && reply.run == f.run
                && reply.model == f.selection.model,
            "wrong reply binding"
        );
        match (
            &reply.result,
            &self.parent.observed.report.outcome,
            self.parent.output.status.code(),
        ) {
            (Answer::Closure { entries }, Outcome::Ok, Some(0)) => {
                ensure!(
                    *entries == self.parent.observed.report.distinct
                        && *entries == u64::try_from(self.parent.observed.cover.len())?,
                    "wrong cover"
                );
            }
            (
                Answer::Invariant { name, occurrence, slot, trace_states },
                Outcome::InvariantViolated { name: actual, trace },
                Some(12),
            ) => {
                let request = &f
                    .inputs
                    .inventory
                    .requests()
                    .get(usize::try_from(*occurrence)?)
                    .context("missing occurrence")?
                    .key;
                ensure!(
                    self.expected == Issuer::Source
                        && slot == occurrence
                        && name == actual
                        && *trace_states == trace.len()
                        && request.name.qualified() == Some(name.as_str())
                        && request.occurrence == *occurrence
                        && matches!(&request.origin, Origin::Setting { position, .. } if position == occurrence),
                    "wrong structural replay"
                );
            }
            (Answer::Deadlock { trace_states }, Outcome::Deadlock { trace }, Some(11)) => {
                ensure!(
                    self.expected == Issuer::Blocked
                        && self.parent.permits_deadlock_replay()
                        && *trace_states == trace.len(),
                    "wrong sealed replay"
                );
            }
            _ => bail!("wrong result polarity"),
        }
        Ok(reply.result)
    }

    // Consume the assignment. Neither the parent nor the endpoint returns a receipt.
    fn dispatch(
        self,
        bytes: &[u8],
        attempt: impl FnOnce(Issuer, &[u8]) -> Result<Process>,
    ) -> Result<Answer> {
        let input = self.check_packet(bytes)?;
        self.parent.frozen.recheck()?;
        self.parent.frozen.checked_ticket()?;
        ensure!(self.parent.check_order(&self.original)?, "#608");
        let process = attempt(self.expected, bytes)?;
        self.parent.frozen.recheck()?;
        ensure!(self.check_packet(bytes)? == input, "retained packet changed");
        self.check_reply(&input, &process)
    }
}
