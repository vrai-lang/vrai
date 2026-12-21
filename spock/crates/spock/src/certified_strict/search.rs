//! #585. A strict run owns one search. Only a sealed installation can
//! submit it to the source checker. An observation alone earns nothing.
mod acceptance;
mod b1;
mod checker;
mod deadline;
mod input;
mod observe;
mod packet;

use crate::certified_strict::search::input::{Call, Frozen};
use crate::certified_strict::{Failure, nonce, tool_directory};
use anyhow::{Context, Result, anyhow};
use serde_json::{Value, json};
use std::{
    path::{Path, PathBuf},
    process::{Command, ExitCode, Output},
    time::{Duration, Instant},
};

// Identity::graph commits to the entry, all original file bytes and import
// edges. This selects the one reviewed enabled closure, never a verdict.
const HANDSHAKE_GRAPH: &str = "01e3a918d72418073999f6de43118e6bd88e8963c5f038a7f76b8e8bd3e5fe39";

fn reviewed_closure(model: &str, graph: &str) -> bool {
    model == "mc" && graph == HANDSHAKE_GRAPH
}

impl Frozen {
    // Keep the full transcript for every possible submission, including replay.
    // Other deadlock-enabled sources still run, but cannot submit a cover.
    fn needs_cover(&self) -> Result<bool> {
        if !self.inputs.program.model.deadlock {
            return Ok(true);
        }
        let graph = self.graph_digest(&self.selection.entry)?;
        Ok(reviewed_closure(&self.selection.model, graph.as_str())
            || (self.selection.model == "halt" && graph.as_str() == checker::HALT_GRAPH))
    }
}

fn failure(error: Failure) -> anyhow::Error {
    anyhow!(error.detail)
}

fn invoke(command: &mut Command) -> Result<Output> {
    deadline::output(command, Instant::now() + Duration::from_secs(600)).map_err(failure)
}

fn decode(bytes: &[u8]) -> Result<Value> {
    let text = std::str::from_utf8(bytes)?;
    let value = serde_json::from_str(text)?;
    spock_types::check_no_duplicate_json_keys(text).map_err(anyhow::Error::msg)?;
    Ok(value)
}

struct Captured {
    frozen: Frozen,
    output: Output,
    public: Value,
    observed: observe::Observation,
    scalar: Option<b1::Assignment>,
}

impl Captured {
    fn permits_deadlock_replay(&self) -> bool {
        self.frozen.inputs.program.model.deadlock
            && self.frozen.checker.as_ref().is_some_and(|c| c.deadlock_replay)
            && self.frozen.selection.entry == "halt.spock"
            && self.frozen.selection.model == "halt"
            && self.observed.identity.graph.as_str() == checker::HALT_GRAPH
    }

    fn search(mut frozen: Frozen) -> Result<Self> {
        frozen.reservation = b1::reserve(&frozen)?;
        if !frozen.capture_cover()? {
            frozen.env.insert("VRAI_CAPTURE_NO_COVER".into(), "1".into());
        }
        let mut child = Command::new(frozen.directory.join("spock"));
        child.current_dir(frozen.snapshot.path()).env_clear().envs(&frozen.env).args(&frozen.argv);
        let output = invoke(&mut child).context("explicit search")?;
        let public = decode(&output.stdout).context("public report")?;
        let observed = observe::observe(&frozen, &output, &public)?;
        let scalar = b1::assign(&frozen, &observed, &output)?;
        Ok(Self { frozen, output, public, observed, scalar })
    }
}

fn collect(directory: &Path, call: Call) -> Result<Captured> {
    let selection = call.selection()?;
    let frozen = Frozen::new(directory, call, selection, nonce().map_err(failure)?)?;
    Captured::search(frozen)
}

pub(crate) fn run(paths: &[PathBuf], model: Option<&str>, root: Option<&Path>) -> ExitCode {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let call = Call::read(&args, paths, model, root);
    let mut engine = None;
    let mut invocation = None;
    let mut files = Vec::new();
    let result = call.and_then(|call| {
        let capture = collect(&tool_directory().map_err(failure)?, call)?;
        invocation = Some(capture.frozen.run.clone());
        files.extend(capture.frozen.inputs.files.keys().cloned());
        engine = Some(json!({"exit": capture.output.status.code(), "report": capture.public}));
        if capture.frozen.reserved_b1() && capture.scalar.is_none() {
            capture.frozen.recheck()?;
            let bind = crate::certified_strict::order::has_continuation(&capture.frozen.inputs.program);
            let reason = if bind {
                crate::certified_strict::order::UNSUPPORTED
            } else {
                "experimental B1 has no provider for this source or outcome"
            };
            let (exit, mut out) = incomplete(&capture.frozen.run, engine.clone(), reason);
            if bind {
                out["order"] = json!({"status": "unsupported", "reason": "nested_action_continuation",
                    "ir_sha256": capture.observed.executed_ir});
            }
            return Ok((exit, out));
        }
        if capture.scalar.is_none() && capture.frozen.inputs.program.model.deadlock {
            use spock_engine::Outcome;
            let refusal = match capture.observed.report.outcome {
                Outcome::Ok
                    if reviewed_closure(
                        &capture.frozen.selection.model,
                        capture.observed.identity.graph.as_str(),
                    ) =>
                {
                    None
                }
                Outcome::Ok => {
                    Some("no reviewed deadlock-enabled closure proof for this source and model")
                }
                Outcome::Deadlock { .. } if capture.permits_deadlock_replay() => None,
                _ => Some(
                    "no reviewed deadlock-enabled replay for this installation, source and outcome",
                ),
            };
            if let Some(reason) = refusal {
                capture.frozen.recheck()?;
                return Ok(incomplete(&capture.frozen.run, engine.clone(), reason));
            }
        }
        let staged = capture.stage()?;
        let input = staged.check(&capture)?;
        let eligible = capture.check_order(&input)?;
        let reply = capture
            .frozen
            .checker
            .as_ref()
            .filter(|_| eligible)
            .map(|checker| checker.verify(&capture, &staged, input.clone()));
        capture.frozen.recheck()?;
        anyhow::ensure!(staged.check(&capture)? == input, "staged digest changed");
        let (exit, mut out) = match reply.transpose()? {
            Some((claim, process)) => capture.accepted(claim, process)?,
            None => report(Ok(&capture.frozen.run), engine.clone()),
        };
        out["order"] = json!({
            "status": if eligible { "eligible" } else { "unsupported" },
            "ir_sha256": capture.observed.executed_ir,
            "packet_sha256": input,
        });
        if !eligible {
            out["order"]["reason"] = json!("nested_action_continuation");
            out["error"] = json!(crate::certified_strict::order::UNSUPPORTED);
        }
        if capture.scalar.is_some() {
            // The single JSON report is the publication boundary. No partial
            // evidence leaves the private directory on a late failure.
            capture.frozen.recheck()?;
            anyhow::ensure!(staged.check(&capture)? == input, "final packet changed");
        }
        Ok((exit, out))
    });
    let (exit, mut out) = result.unwrap_or_else(|err| report(Err(&err), engine));
    out["invocation"] = json!(invocation);
    out["files"] = json!(files);
    println!("{out}");
    ExitCode::from(exit)
}

fn report(result: Result<&str, &anyhow::Error>, engine: Option<Value>) -> (u8, Value) {
    match result {
        Ok(run) => incomplete(
            run,
            engine,
            "experimental Rust capture only: source and lowering verification unavailable",
        ),
        Err(err) => {
            let out = json!({"verdict": "evidence_failure", "exit": 150,
                "evidence": null, "engine": engine, "error": format!("{err:#}")});
            (150, out)
        }
    }
}

fn incomplete(run: &str, engine: Option<Value>, reason: &str) -> (u8, Value) {
    let out = json!({
        "verdict": "incomplete", "exit": 15, "evidence": null,
        "invocation": run, "engine": engine, "error": reason,
    });
    (15, out)
}
