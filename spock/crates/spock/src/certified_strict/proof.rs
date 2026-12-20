//! Experimental proof-only entry point. Never dispatches an engine or v1 collector.
mod bundle;
mod deadline;

use crate::certified_strict::proof::bundle::{Bundle, Stage};
use crate::certified_strict::{
    Failure, Local, Selection, fail, inventory, malformed, nonce, sha256, text,
};
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, ValueEnum, parser::ValueSource};
use serde::Serialize;
use serde_json::{Value, json};
use spock_report::evidence::{
    CertificationSetup, ClaimKind, EXIT_EVIDENCE, EvidenceError, ExecutionProfile, Mandatory, Name,
    RequestInventory, RunIdentity, ToolIdentity,
    outcome::{EffectiveLimits, Exhaustion, Mode, Phase, Stop},
    proof_only::{
        Candidate, Conclusion, Domain, Policy, Process, Report, Schema, Scope, assess_in,
    },
};
use std::{process::ExitCode, sync::Arc, time::Instant};

#[derive(Clone, Copy, PartialEq, Eq, Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Strategy {
    Auto,
    Finite,
    /// Graduated finite mode: one finite attempt, no retry, typed stops and its own wall limit.
    FiniteOnly,
    Replay,
    Inductive,
    Parametric,
}

impl Strategy {
    fn choose(self, args: &CheckArgs, local: &Local) -> (Self, &'static str) {
        match self {
            Self::Auto if args.witness.is_some() => (Self::Replay, "supplied witness"),
            Self::Auto if args.family.is_some() => (Self::Parametric, "positive atom family"),
            Self::Auto if !local.program.model.inductive.is_empty() => {
                (Self::Inductive, "explicit strengthening")
            }
            Self::Auto => (Self::Finite, "fixed instance"),
            chosen => (chosen, "pinned"),
        }
    }

    fn is_finite(self) -> bool {
        matches!(self, Self::Finite | Self::FiniteOnly)
    }
}

/// The finite-only wall envelope, installed next to the driver once it has been measured.
/// Without it finite-only is unavailable, which is an installation failure, never a refusal.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    wall_ms: std::num::NonZeroU64,
    /// Where the measurement that fixed `wall_ms` is recorded.
    measurement: spock_report::evidence::Text,
}

fn envelope() -> Result<Envelope, Failure> {
    let path =
        crate::certified_strict::tool_directory()?.join("proof-only").join("finite-only.json");
    let bytes = std::fs::read(&path).or_else(|e| {
        fail(EvidenceError::Missing, format!("finite-only wall envelope is not configured: {e}"))
    })?;
    serde_json::from_slice(&bytes).map_err(decode_error)
}

// Inspect the parser's actual argument IDs, including aliases and explicitly
// passed defaults. A new search option must be reviewed before we accept it.
fn unsupported_option() -> Result<Option<String>, Failure> {
    let command = Cli::command();
    let matches = command.clone().try_get_matches().or_else(|e| malformed(e.to_string()))?;
    let args = matches.subcommand_matches("check").unwrap_or(&matches);
    let spec = command.find_subcommand("check").unwrap_or(&command);
    for arg in spec.get_arguments() {
        let id = arg.get_id().as_str();
        if args.value_source(id) == Some(ValueSource::CommandLine)
            && !matches!(
                id,
                "paths"
                    | "model"
                    | "root"
                    | "json"
                    | "no_cache"
                    | "experimental_certify"
                    | "witness"
                    | "family"
                    | "max_distinct"
            )
        {
            return Ok(Some(format!("unsupported setting --{}", arg.get_long().unwrap_or(id))));
        }
    }
    Ok(None)
}

fn refusal(
    args: &CheckArgs,
    strategy: Strategy,
    goals: &RequestInventory,
    local: &Local,
) -> Result<Option<String>, Failure> {
    if let Some(option) = unsupported_option()? {
        return Ok(Some(option));
    }
    let reason = if cfg!(feature = "experimental-compat-profile") {
        "unverified execution profile"
    } else if args.witness.is_some() && strategy != Strategy::Replay {
        "only replay accepts --witness"
    } else if strategy == Strategy::Replay && args.witness.is_none() {
        "replay requires --witness"
    } else if strategy == Strategy::Parametric && args.family.is_none() {
        "parametric requires --family"
    } else if args.family.is_some() && !matches!(strategy, Strategy::Parametric | Strategy::Replay)
    {
        "fixed strategy cannot certify a family"
    } else if args.max_distinct.is_some() && !strategy.is_finite() {
        "--max-distinct requires finite"
    } else if args.max_distinct.is_some_and(|n| n == 0 || n > 1024) {
        "finite state cap must be in 1..=1024"
    } else if goals.requests().iter().any(|r| r.key.kind != ClaimKind::Invariant) {
        "only state invariant requests are supported"
    } else if !local.program.model.fairness.is_empty() {
        "fairness is outside the safety fragment"
    } else if strategy != Strategy::Inductive && !local.program.model.inductive.is_empty() {
        "explicit strengthening requires induction"
    } else if strategy == Strategy::FiniteOnly
        && goals.mandatory().contains(&Mandatory::Constraints)
    {
        "finite-only refuses state constraints"
    } else {
        return Ok(None);
    };
    Ok(Some(reason.to_owned()))
}

struct Answer {
    report: Report,
    artifact: Option<Value>,
}

fn decode_error(e: serde_json::Error) -> Failure {
    Failure { error: EvidenceError::Malformed(e.to_string()), detail: e.to_string() }
}

fn verification_peak(
    metrics: &Value,
    strategy: Strategy,
    filtered: bool,
    domain: &Domain,
) -> Result<u64, Failure> {
    let expected: &[&str] = match strategy {
        Strategy::Inductive => &[
            "InductionSelect",
            "InductionInput",
            "InductionBase",
            "InductionSafety",
            "InductionAdvance",
            "DriverResult",
        ],
        Strategy::Parametric => &[
            "InductionSelect",
            "ParametricInput",
            "ParametricBase",
            "ParametricStep",
            "DriverUniversal",
        ],
        Strategy::Replay if !matches!(domain, Domain::Instance) => {
            &["InductionSelect", "ParametricInput", "DriverReplay"]
        }
        _ if filtered => &["FilteredVerify"],
        _ => &["FiniteVerify"],
    };
    let Some(phases) = metrics.as_array() else {
        return malformed("missing verification phases");
    };
    if phases.len() != expected.len() {
        return malformed("wrong verification phase count");
    }
    let mut peak = 0;
    for (row, name) in phases.iter().zip(expected) {
        let Some(bytes) = row["peak_bytes"].as_u64() else {
            return malformed("missing verifier RSS");
        };
        if row["phase"] != *name
            || bytes == 0
            || bytes > 16384u64 << 20
            || !row["wall"].as_f64().is_some_and(|v| v > 0.0 && v.is_finite())
        {
            return malformed("invalid verification phase");
        }
        peak = peak.max(bytes);
    }
    Ok(peak)
}

fn execute(
    args: &CheckArgs,
    requested: Strategy,
    out: &mut Value,
    start: Instant,
) -> Result<Answer, Failure> {
    let invocation = nonce()?;
    out["invocation"] = json!(invocation);
    let selection = Arc::new(Selection::of(
        &args.suite.paths,
        args.suite.model.as_deref(),
        args.suite.root.as_deref(),
    )?);
    let local = Local::load(&selection)?;
    let model = selection.model_key()?;
    let expected = inventory(&model, &local.program, &local.names)?;
    // F0029 always proves typing and checks the generated predicate, if present.
    let mut mandatory = expected.mandatory().clone();
    mandatory.insert(spock_report::evidence::Mandatory::TypeChecks);
    let goals = RequestInventory::new(model.clone(), expected.requests().to_vec(), mandatory)
        .map_err(|error| Failure { detail: format!("{error:?}"), error })?;
    let (strategy, reason) = requested.choose(args, &local);
    out["strategy"] = json!(strategy);
    out["selection_reason"] = json!(reason);
    let mode = if strategy == Strategy::FiniteOnly { Mode::FiniteOnly } else { Mode::Experimental };
    let wall = match mode {
        Mode::FiniteOnly => {
            let envelope = envelope()?;
            out["envelope"] = json!({"measurement": envelope.measurement});
            Some(envelope.wall_ms.get())
        }
        Mode::Experimental => None,
    };
    let domain = match &args.family {
        None => Domain::Instance,
        Some(s) => {
            Domain::PositiveAtoms { carrier: Name::parse(s).or_else(|e| malformed(e.to_string()))? }
        }
    };
    let refused = refusal(args, strategy, &goals, &local)?;
    let witness = match (&args.witness, &refused) {
        (Some(path), None) => Some(
            std::fs::read_to_string(path)
                .or_else(|e| fail(EvidenceError::Missing, e.to_string()))?,
        ),
        _ => None,
    };
    let states = strategy.is_finite().then_some(args.max_distinct.unwrap_or(1024));
    let mut limits = json!({"states": states, "memory_mib":16384, "threads":1});
    if let Some(wall) = wall {
        limits["wall_ms"] = json!(wall);
    }
    let typed_limits = EffectiveLimits { states, depth: None, memory_bytes: None, wall_ms: wall };
    out["limits"] = limits.clone();
    let finite_window = requested == Strategy::Auto
        && strategy == Strategy::Finite
        && args.max_distinct.is_none()
        && refused.is_none()
        && cfg!(unix);
    let budget = finite_window.then(|| {
        json!({
            "window_ms":deadline::WINDOW.as_millis(),"reserve_ms":deadline::RESERVE.as_millis()
        })
    });
    out["retry_budget"] = json!(budget);
    let end = start + deadline::WINDOW;
    let bundle =
        if refused.is_none() { Some(Bundle::load(&selection, &local, None)?) } else { None };
    let tools = match &bundle {
        Some(b) => b.tools.clone(),
        None => ToolIdentity { spock: text("not_run")?, exporter: text("not_run")?, checker: None },
    };
    let program = serde_json::to_value(&local.program).map_err(decode_error)?;
    let surface = bundle.as_ref().map(|b| &b.surface);
    let settings = json!({"policy":Policy::ProofOnly, "requested":requested, "selected":strategy,
        "domain": domain, "limits":limits, "witness":witness.as_ref().map(|w| sha256(w.as_bytes())).transpose()?,
        "program":program, "surface":surface, "requests": goals.requests(), "mandatory":goals.mandatory(),
        "refusal":refused, "attempt":1,"retry_budget":budget});
    let run = RunIdentity {
        model,
        graph: local.graph.clone(),
        settings: sha256(&serde_json::to_vec(&settings).map_err(decode_error)?)?,
        profile: ExecutionProfile::Standard,
        tools,
        certification: Some(CertificationSetup {
            toolchain: text("leanprover/lean4:v4.37.0")?,
            strategy: text(out["strategy"].as_str().unwrap_or_default())?,
            assumptions: [
                text("stock Lean kernel: propext, Classical.choice, Quot.sound")?,
                text("trusted Surface export and quotation")?,
                text("trusted CLI binding, templates and verifier installation")?,
            ]
            .into(),
        }),
        invocation: text(&invocation)?,
    };
    let assess_result = |identity: &RunIdentity, conclusion: Conclusion, process: Process<'_>| {
        let candidate = Candidate {
            schema: Schema::V2,
            policy: Policy::ProofOnly,
            scope: Scope::SurfaceAndCore,
            domain: domain.clone(),
            identity: identity.clone(),
            conclusion,
        };
        assess_in(identity, &goals, candidate, process, mode, &typed_limits)
            .map_err(|error| Failure { detail: format!("{error:?}"), error })
    };
    let Some(bundle) = &bundle else {
        let conclusion = Conclusion::Unsupported {
            reason: text(refused.as_deref().unwrap_or_default())?,
            affected: vec![],
        };
        return Ok(Answer {
            report: assess_result(&run, conclusion, Process::NotRun)?,
            artifact: None,
        });
    };
    let names = |ids: &[spock_ir::FnId]| {
        ids.iter()
            .map(|id| match local.program.fns.get(id.index()) {
                Some(f) => Ok(f.name.clone()),
                None => malformed("missing model function"),
            })
            .collect::<Result<Vec<_>, Failure>>()
    };
    let check_inputs = |deadline| {
        let selected = Arc::clone(&selection);
        let files: Vec<_> = local.files.keys().map(|p| selected.root.join(p)).collect();
        let again = deadline::read(deadline, move || {
            if files.iter().any(|file| !file.is_file()) {
                return malformed(
                    "source changed during certification: missing or nonregular file",
                );
            }
            Local::load(&selected)
        })?;
        if again.graph != local.graph
            || serde_json::to_value(&again.program).map_err(decode_error)? != program
            || Bundle::load(&selection, &again, deadline)? != *bundle
        {
            return malformed("source, settings, export or tools changed during certification");
        }
        if let Some(end) = deadline {
            deadline::check(end)?;
        }
        Ok(())
    };
    // No recursive dispatch. The second request can only be fixed induction
    // over the exact subject of the first, with a fresh settings digest.
    let mut attempt = |identity: &RunIdentity,
                       selected: Strategy,
                       why: &str,
                       effective: &Value,
                       retry: Option<(&Value, Instant)>| {
        let began = Instant::now();
        let Some(attempts) = out["attempts"].as_array_mut() else {
            return malformed("missing attempt history");
        };
        attempts
            .push(json!({"strategy":selected,"selection_reason":why,"settings":identity.settings,
            "limits":effective,"started_ms":began.duration_since(start).as_millis()}));
        let Some(summary) = attempts.last_mut() else {
            return malformed("missing strategy attempt");
        };
        let mut request = json!({"identity":identity,"surface":surface,"domain":domain,"limits":effective,
            "requests":goals.requests(),"mandatory":goals.mandatory(),
            "assumptions":names(&local.program.model.assumptions)?,
            "inductive":names(&local.program.model.inductive)?});
        if let Some((history, _)) = retry {
            request["retry"] = history.clone();
        }
        let policy_end = retry.map(|_| end);
        let proposal =
            bundle.propose(&request, witness.as_deref(), retry.map(|(_, until)| until))?;
        summary["proposal_ms"] = json!(began.elapsed().as_millis());
        if let Some((_, until)) = retry {
            deadline::check(until)?;
        }
        if proposal.peak_bytes == 0 || proposal.peak_bytes > 16384u64 << 20 {
            return malformed("invalid proposal RSS");
        }
        if let Some(cap) = proposal.cap {
            if !selected.is_finite()
                || !matches!(&proposal.conclusion, Conclusion::Inconclusive { .. })
                || cap.limit != cap.admitted
                || Some(cap.limit) != effective["states"].as_u64()
            {
                return malformed("inconsistent finite state cap");
            }
        }
        // The typed stop and the attempt's cap must describe the same stop.
        if let Conclusion::Inconclusive { stop: Some(stop), .. } = &proposal.conclusion {
            let typed = match stop {
                Stop::Exhausted(Exhaustion::States {
                    phase: Phase::Search,
                    stage,
                    limit,
                    observed,
                }) => Some((*stage, *limit, *observed)),
                _ => None,
            };
            let attempt = proposal.cap.map(|cap| (cap.stage.typed(), cap.limit, cap.admitted));
            if typed != attempt {
                return malformed("typed stop and finite state cap disagree");
            }
        }
        let mut peak = proposal.peak_bytes;
        let mut verification = None;
        let (report, artifact) = match proposal.conclusion {
            conclusion @ (Conclusion::Safe { .. }
            | Conclusion::Violation { .. }
            | Conclusion::RequiredViolation { .. }) => {
                let packet =
                    serde_json::to_vec(&json!({"request":request,"artifact":proposal.artifact}))
                        .map_err(decode_error)?;
                let checked = bundle.verify(&packet, policy_end)?;
                let metrics: Value =
                    serde_json::from_slice(&checked.stderr).map_err(decode_error)?;
                peak = peak.max(verification_peak(
                    &metrics,
                    selected,
                    goals.mandatory().contains(&Mandatory::Constraints),
                    &domain,
                )?);
                let process = Process::Finished {
                    sent: sha256(&packet)?,
                    exit: checked.status.code(),
                    stdout: &checked.stdout,
                };
                let report = assess_result(identity, conclusion, process)?;
                verification = Some(metrics);
                (report, Some(proposal.artifact))
            }
            conclusion => {
                if !proposal.artifact.is_null() {
                    return malformed("evidence on incomplete proposal");
                }
                (assess_result(identity, conclusion, Process::NotRun)?, None)
            }
        };
        let diagnostic = json!(report.conclusion());
        summary["status"] = diagnostic["status"].clone();
        summary["cap"] = json!(proposal.cap);
        summary["diagnostic"] =
            json!(diagnostic.get("obligation").or_else(|| diagnostic.get("reason")));
        summary["wall_ms"] = json!(began.elapsed().as_millis());
        summary["peak_bytes"] = json!(peak);
        let summary = summary.clone();
        if let Some(metrics) = verification {
            out["verification"] = metrics;
        }
        out["peak_bytes"] = json!(peak.max(out["peak_bytes"].as_u64().unwrap_or_default()));
        Ok((Answer { report, artifact }, proposal.cap, summary))
    };
    let (first, cap, summary) = attempt(&run, strategy, reason, &limits, None)?;
    let Some(stop) = cap.filter(|_| mode == Mode::Experimental) else {
        // Finite-only never retries, so it records no skipped alternative.
        check_inputs(None)?;
        return Ok(first);
    };
    let skip = if stop.stage == Stage::Initial {
        Some("initial frontier")
    } else if !finite_window {
        Some("finite only")
    } else if goals.mandatory().contains(&Mandatory::Constraints) {
        Some("constraints")
    } else if !matches!(first.report.conclusion(), Conclusion::Inconclusive { .. }) {
        Some("unsupported prerequisite")
    } else if deadline::proposal_deadline(start, Instant::now()).is_none() {
        Some("verification reserve")
    } else {
        None
    };
    if let Some(why) = skip {
        out["retry_skipped"] = json!(why);
        check_inputs(None)?;
        return Ok(first);
    }
    check_inputs(Some(end))?;
    let Some(proposal_end) = deadline::proposal_deadline(start, Instant::now()) else {
        out["retry_skipped"] = json!("verification reserve");
        return Ok(first);
    };
    let second_limits = json!({"states":null,"memory_mib":16384,"threads":1});
    let history = json!({"budget":budget,"first":summary});
    let retry_settings = json!({"attempt":2,"selected":Strategy::Inductive,"limits":second_limits,
                              "retry":history});
    let mut next = run;
    next.settings = sha256(&serde_json::to_vec(&retry_settings).map_err(decode_error)?)?;
    let Some(certification) = next.certification.as_mut() else {
        return malformed("missing certification");
    };
    certification.strategy = text("inductive")?;
    let (second, _, _) = attempt(
        &next,
        Strategy::Inductive,
        "successor cap",
        &second_limits,
        Some((&history, proposal_end)),
    )?;
    check_inputs(Some(end))?;
    if matches!(second.report.conclusion(), Conclusion::Unsupported { .. }) {
        // The method refused. The original finite obligation is still open.
        return Ok(first);
    }
    out["strategy"] = json!(Strategy::Inductive);
    out["selection_reason"] = json!("successor cap");
    out["limits"] = second_limits;
    Ok(second)
}

pub(crate) fn run(args: &CheckArgs, requested: Strategy) -> ExitCode {
    let start = Instant::now();
    let mut out = json!({"requested_strategy":requested,"policy":Policy::ProofOnly,"attempts":[]});
    let response = execute(args, requested, &mut out, start).and_then(|answer| {
        let code = answer.report.exit_code();
        out["evidence"] = json!(answer.report);
        out["artifact"] = json!(answer.artifact);
        out["exit"] = json!(code);
        out["verdict"] = json!(match code {
            0 => "certified",
            1 => "certified_violation",
            _ => "incomplete",
        });
        out["wall_ms"] = json!(start.elapsed().as_millis());
        let response = out.to_string();
        // A staged receipt must never escape after the shared deadline,
        // even if the last recheck or serialization consumed the reserve.
        if out["attempts"].get(1).is_some() {
            deadline::check(start + deadline::WINDOW)?;
        }
        Ok((code, response))
    });
    let (code, rendered) = match response {
        Ok(ready) => ready,
        Err(e) => {
            let error = json!(format!("{:?}: {}", e.error, e.detail));
            if let Some(fields) = out.as_object_mut() {
                fields.remove("verification");
                fields.remove("evidence");
                fields.remove("artifact");
            }
            if let Some(row) = out["attempts"].as_array_mut().and_then(|rows| rows.last_mut()) {
                row["status"] = json!("evidence_failure");
                row["diagnostic"] = error.clone();
                if let Some(ms) = row["started_ms"].as_u64() {
                    row["wall_ms"] =
                        json!(start.elapsed().as_millis().saturating_sub(u128::from(ms)));
                }
                let failed = row.clone();
                for field in ["strategy", "selection_reason", "limits"] {
                    out[field] = failed[field].clone();
                }
            }
            out["error"] = error;
            out["exit"] = json!(EXIT_EVIDENCE);
            out["verdict"] = json!("evidence_failure");
            out["wall_ms"] = json!(start.elapsed().as_millis());
            (EXIT_EVIDENCE, out.to_string())
        }
    };
    println!("{rendered}");
    ExitCode::from(u8::try_from(code).unwrap_or(150))
}
