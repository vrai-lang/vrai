//! Private transport to B1/B2. Nothing here reads a caller-supplied packet.
use crate::certified_strict::search::{
    Captured, checker::Contract, decode, failure, input::Frozen,
};
use crate::certified_strict::{order::has_continuation, python_digest, settings, sha256};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use spock_engine::Outcome;
use spock_ir::{Program, Value as Row};
use spock_report::evidence::{Digest, Mandatory, Request};
use std::{collections::BTreeSet, fs, io::Write};
use tempfile::TempDir;

#[cfg(test)]
mod tests;

#[derive(Serialize, PartialEq)]
pub(super) struct Identity {
    entry: String,
    model: String,
    bindings: Digest,
    sources: Digest,
    pub(super) graph: Digest,
    pub(super) settings: Digest,
    tools: Digest,
    run: String,
}

fn digest(value: &Value) -> Result<Digest> {
    python_digest(value).map_err(failure)
}

impl Frozen {
    pub(super) fn graph_digest(&self, entry: &str) -> Result<Digest> {
        digest(&json!([entry, self.inputs.files, self.inputs.edges]))
    }
}

impl Identity {
    // The source reads, import resolutions and pins have been compared in full.
    pub fn new(
        f: &Frozen,
        entry: &str,
        model: &str,
        bindings: &Value,
        options: &Value,
        run: &str,
    ) -> Result<Self> {
        Ok(Self {
            entry: entry.into(),
            model: model.into(),
            run: run.into(),
            bindings: digest(bindings)?,
            sources: digest(&json!(f.inputs.files))?,
            graph: f.graph_digest(entry)?,
            settings: digest(options)?,
            tools: digest(&json!(f.pins))?,
        })
    }
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Ok,
    Invariant,
    Deadlock,
}

#[derive(Serialize)]
struct Packet<'a> {
    schema: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    contract: Option<Contract>,
    requested: Identity,
    observed: &'a Identity,
    options: &'a [(String, String)],
    graph: &'a Value,
    program: &'a Program,
    settings: Value,
    requests: &'a [Request],
    mandatory: &'a BTreeSet<Mandatory>,
    capture: Digest,
    cached: bool,
    unchecked: &'a [String],
    distinct: u64,
    exit: i32,
    kind: Kind,
    cover: &'a [Row],
    rows: Vec<Row>,
    name: &'a str,
    origin: Option<&'a Identity>,
}

impl Captured {
    pub(super) fn contract(&self) -> Option<Contract> {
        match (self.frozen.provider, &self.observed.report.outcome) {
            (Some(Contract::Recording), Outcome::Deadlock { .. }) => Some(Contract::Deadlock),
            (issuer, _) => issuer,
        }
    }

    // Binding is checked again at acceptance, even if a different provider
    // supplies a well-formed answer. A stale packet is an evidence failure.
    pub(super) fn check_order(&self, input: &Digest) -> Result<bool> {
        let packet = self.packet()?;
        ensure!(
            sha256(&self.wire(&packet)?).map_err(failure)? == *input,
            "continuation check: wrong executed packet"
        );
        ensure!(
            digest(&serde_json::to_value(packet.program)?)? == self.observed.executed_ir,
            "continuation check: wrong executed IR"
        );
        let eligible = !has_continuation(packet.program);
        ensure!(
            !eligible || packet.program.model.refinements.is_empty(),
            "refinement captures are refusal only"
        );
        Ok(eligible)
    }

    pub(super) fn trace_digest(&self) -> Result<Digest> {
        digest(&serde_json::to_value(self.packet()?.rows)?)
    }

    fn packet(&self) -> Result<Packet<'_>> {
        let f = &self.frozen;
        let s = &f.selection;
        let i = &f.inputs;
        let (kind, name, rows, origin) = match &self.observed.report.outcome {
            Outcome::Ok => {
                ensure!(
                    u64::try_from(self.observed.cover.len())? == self.observed.report.distinct,
                    "cannot stage an incomplete cover"
                );
                (Kind::Ok, "", vec![], None)
            }
            Outcome::Deadlock { trace } if i.program.model.deadlock => {
                let rows = trace
                    .iter()
                    .map(|step| Row::Struct(i.program.state, step.fields.clone()))
                    .collect();
                (Kind::Deadlock, "", rows, Some(&self.observed.identity))
            }
            Outcome::InvariantViolated { name, trace } if !i.program.model.deadlock => {
                let rows = trace
                    .iter()
                    .map(|step| Row::Struct(i.program.state, step.fields.clone()))
                    .collect();
                (Kind::Invariant, name.as_str(), rows, Some(&self.observed.identity))
            }
            _ => bail!("no packet for this outcome"),
        };
        let requested = Identity::new(
            f,
            &s.entry,
            &s.model,
            &json!([s.model, i.program.consts, i.program.types]),
            &settings(),
            &f.run,
        )?;
        ensure!(requested == self.observed.identity, "invocation identity differs");
        let exit = self.output.status.code().context("no engine exit")?;
        let capture = digest(&json!([
            f.argv,
            f.env,
            f.pins,
            sha256(&self.output.stderr).map_err(failure)?,
            sha256(&self.output.stdout).map_err(failure)?,
            exit
        ]))?;
        // #621 binds the exact /1 capture. The parent and /3 reply bind its provider.
        let contract = self.contract();
        #[cfg(feature = "experimental-handshake-installed")]
        let contract = contract.filter(|c| *c != Contract::Handshake);
        #[cfg(feature = "experimental-multi-issuer")]
        let contract = contract.filter(|c| *c != Contract::TCommit);
        Ok(Packet {
            contract,
            schema: if contract.is_some() {
                "vrai.rust-search/3"
            } else if matches!(kind, Kind::Deadlock) {
                "vrai.rust-search/2"
            } else {
                "vrai.rust-search/1"
            },
            requested,
            observed: &self.observed.identity,
            options: &f.call.options,
            graph: &i.graph,
            program: &i.program,
            settings: settings(),
            requests: i.inventory.requests(),
            mandatory: i.inventory.mandatory(),
            capture,
            cached: false,
            unchecked: &self.observed.report.unchecked,
            distinct: self.observed.report.distinct,
            exit,
            kind,
            cover: &self.observed.cover,
            rows,
            name,
            origin,
        })
    }

    // The signed tcommit subject binds the ordered edges as well as the /1 VM capture.
    fn wire(&self, packet: &Packet<'_>) -> Result<Vec<u8>> {
        #[cfg(feature = "experimental-multi-issuer")]
        if self.contract() == Some(Contract::TCommit) {
            let checker = self.frozen.checker.as_ref().context("missing tcommit provider")?;
            let emissions = checker.emissions()?;
            return Ok(serde_json::to_vec(&json!({
                "contract": Contract::TCommit, "packet": packet, "emissions": emissions
            }))?);
        }
        Ok(serde_json::to_vec(packet)?)
    }

    pub(super) fn stage(&self) -> Result<Staged> {
        let directory = tempfile::tempdir()?;
        let bytes = self.wire(&self.packet()?)?;
        let path = directory.path().join("rust-run.json");
        fs::File::create_new(path)?.write_all(&bytes)?;
        Ok(Staged { directory, bytes })
    }
}

pub(super) struct Staged {
    pub directory: TempDir,
    bytes: Vec<u8>,
}

impl Staged {
    // At both boundaries, use the retained child observation as authority. In
    // particular a legal second interleaving can pass replay and every scalar check.
    pub fn check(&self, captured: &Captured) -> Result<Digest> {
        let path = self.directory.path().join("rust-run.json");
        ensure!(path.symlink_metadata()?.is_file(), "invalid staged file");
        let bytes = fs::read(path)?;
        let packet = decode(&bytes)?;
        #[cfg(feature = "experimental-multi-issuer")]
        let packet = if captured.contract() == Some(Contract::TCommit) {
            ensure!(
                bytes == captured.wire(&captured.packet()?)?,
                "staged packet differs from tcommit subject"
            );
            packet["packet"].clone()
        } else {
            packet
        };
        let rows: Vec<Row> = serde_json::from_value(packet["rows"].clone())?;
        match &captured.observed.report.outcome {
            Outcome::InvariantViolated { trace, .. } | Outcome::Deadlock { trace } => {
                let state = captured.frozen.inputs.program.state;
                ensure!(trace.len() == rows.len() && trace.iter().zip(&rows).all(|(step, row)|
                    matches!(row, Row::Struct(id, fields) if *id == state && fields == &step.fields)),
                    "staged trace differs from engine observation");
            }
            Outcome::Ok => ensure!(rows.is_empty(), "trace on a closure"),
            _ => bail!("unsupported observation"),
        }
        ensure!(
            packet["cover"] == serde_json::to_value(&captured.observed.cover)?,
            "staged cover differs from engine observation"
        );
        ensure!(
            packet == serde_json::to_value(captured.packet()?)?,
            "staged packet differs from parent observation"
        );
        ensure!(self.bytes == bytes, "staged bytes changed");
        sha256(&bytes).map_err(failure)
    }
}
