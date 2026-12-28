//! Experimental single-selection proof driver. Resolve the complete request
//! before selecting any fixed-size strategy.
use crate::cloud_cmd::{CloudTargetArgs, Target};
use crate::prove::scope;
use crate::source_certificate::{
    Condition, ConditionalRecurrence, Disposition, Engine, FiniteBudget, LIMIT, Limits, Model,
    Premise, Reply, Run, graph, invoke, load_with, selected,
};
use crate::suite::SuiteArgs;
use anyhow::{Result, ensure};
use clap::{CommandFactory, parser::ValueSource};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use spock_ir::{BinOp, ExprKind, Program, Type};
use spock_report::json::{ProofInput, ProofScope, Scope};
use spock_syntax::ast::{File, Item, ModelEntry};
use spock_types::{Constants, Disk, Entry, SourceRoot};
use std::{collections::BTreeMap, process::ExitCode, str::FromStr};

#[derive(Clone, Copy, clap::ValueEnum, PartialEq, Eq)]
pub(crate) enum Backend {
    Smt,
    Kernel,
}

#[derive(Clone, Debug)]
pub(crate) struct Variation {
    name: String,
    bounds: Option<(i64, Option<i64>)>,
}

impl FromStr for Variation {
    type Err = String;

    fn from_str(raw: &str) -> Result<Self, String> {
        let (name, domain) = raw.split_once('=').map_or((raw, None), |(n, d)| (n, Some(d)));
        if name.is_empty()
            || name.starts_with(|c: char| c.is_ascii_digit())
            || !name.chars().all(|c| c == '_' || c.is_alphanumeric())
        {
            return Err("expected NAME or NAME=LOW..HIGH".into());
        }
        let bounds = if let Some(domain) = domain {
            let (lo, hi) = domain.split_once("..").ok_or("expected LOW..HIGH or LOW..")?;
            let low = lo.parse::<i64>().map_err(|_| "invalid lower bound")?;
            let high = if hi.is_empty() {
                None
            } else {
                Some(
                    hi.strip_prefix('=')
                        .unwrap_or(hi)
                        .parse::<i64>()
                        .map_err(|_| "invalid upper bound")?,
                )
            };
            if high.is_some_and(|h| h < low) {
                return Err("empty domain".into());
            }
            Some((low, high))
        } else {
            None
        };
        Ok(Self { name: name.into(), bounds })
    }
}

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Axis {
    name: String,
    low: i64,
    high: Option<i64>,
    unset: bool,
}

// A lower bound must follow directly from an assumption, never from the
// anchor, a sample, or the range a particular strategy happens to support.
fn admitted(program: &Program, name: &str) -> Option<(i64, i64)> {
    let index = program.consts.iter().position(|c| c.name == name)?;
    let mut low = match program.tys.get(program.consts[index].ty.index())? {
        Type::Int => i64::MIN,
        Type::Nat => 0,
        _ => return None,
    };
    let mut high = i64::MAX;
    for id in &program.model.assumptions {
        let ExprKind::Binary(op, lhs, rhs) = &program.fns.get(id.index())?.body.kind else {
            continue;
        };
        let (ExprKind::Const(c), ExprKind::Int(n)) = (&lhs.kind, &rhs.kind) else { continue };
        if c.index() != index {
            continue;
        }
        match op {
            BinOp::Ge => low = low.max(*n),
            BinOp::Gt => low = low.max(n.checked_add(1)?),
            BinOp::Le => high = high.min(*n),
            BinOp::Lt => high = high.min(n.checked_sub(1)?),
            _ => {}
        }
    }
    Some((low, high))
}

fn resolve(
    proof: &mut ProofScope,
    program: &Program,
    vary: &[Variation],
) -> Result<Vec<Axis>, String> {
    let mut requested = BTreeMap::new();
    let mut error = None;
    for v in vary {
        if requested.insert(v.name.as_str(), v.bounds).is_some() {
            error = Some(format!("duplicate --vary {}", v.name));
        }
        if !proof.varying.iter().any(|x| x.name == v.name) {
            let anchor = proof.fixed.remove(&v.name);
            let kind = if anchor.is_none() {
                error = Some(format!("{} is not a model input", v.name));
                "unknown"
            } else if program.types.iter().any(|t| t.name == v.name) {
                "type"
            } else {
                "const"
            };
            proof.varying.push(ProofInput {
                name: v.name.clone(),
                kind,
                domain: "declared type".into(),
                anchor,
            });
        }
    }
    let mut axes = Vec::new();
    for item in &mut proof.varying {
        let explicit = requested.get(item.name.as_str()).copied().flatten();
        let domain = if item.kind == "type" {
            Some(explicit.unwrap_or((1, None)))
        } else {
            admitted(program, &item.name)
                .map(|(lo, hi)| match explicit {
                    None => (lo, Some(hi)),
                    Some((l, h)) => (l, Some(h.unwrap_or(hi))),
                })
                .or(explicit)
        };
        if let Some((low, high)) = domain {
            item.domain = high.map_or_else(|| format!("{low}.."), |h| format!("{low}..={h}"));
            axes.push(Axis { name: item.name.clone(), low, high, unset: item.anchor.is_none() });
        }
    }
    proof.scope = if proof.varying.is_empty() {
        Scope::Instance
    } else if axes.iter().any(|a| a.high.is_none()) {
        Scope::Every
    } else {
        Scope::Range
    };
    error.map_or(Ok(axes), Err)
}

#[derive(Clone, Serialize)]
struct Receipt {
    #[serde(flatten)]
    proof: ProofScope,
    model: String,
    requested: Vec<String>,
    #[serde(skip)]
    base_safety: Vec<String>,
    #[serde(skip)]
    inductive: Vec<String>,
    #[serde(skip)]
    steps: Vec<String>,
    #[serde(skip)]
    inductive_checked: bool,
    #[serde(skip)]
    steps_checked: bool,
    constraints: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    request: Option<String>,
}

enum Outcome {
    Proved,
    Refuted,
    RefutedAtExcludedSuccessor,
    SafetyOnly,
    Incomplete,
    Error,
}

struct Answer {
    outcome: Outcome,
    result: Value,
    // Keep this with the accepted answer. A late resource refusal replaces the
    // answer but still uses the original request receipt.
    conditional_recurrence: Option<ConditionalRecurrence>,
}

impl std::fmt::Display for ConditionalRecurrence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let condition = match self.condition {
            Condition::EachGuardEventuallyAlways => {
                "for each binding all sufficiently late steps take its action or stutter"
            }
        };
        let premise = match self.premise {
            Premise::Unknown => "unknown",
            Premise::Witnessed => "witnessed",
            Premise::Impossible => "impossible, so the implication is vacuous",
        };
        write!(
            f,
            "constrained implication proved for properties@{}[{}] on admitted fair runs. \
             If {condition}, the goal recurs. Premise: {premise}",
            self.position, self.index
        )
    }
}

impl Answer {
    fn open(why: impl Into<String>) -> Self {
        Self {
            outcome: Outcome::Incomplete,
            result: json!({"reason":why.into()}),
            conditional_recurrence: None,
        }
    }

    fn failed(error: anyhow::Error) -> Self {
        Self {
            outcome: Outcome::Error,
            result: json!({"reason":error.to_string()}),
            conditional_recurrence: None,
        }
    }

    fn emit(&self, receipt: &Receipt, json: bool) -> u8 {
        let mut row = json!(receipt);
        row["experimental"] = json!(true);
        row["unsigned"] = json!(true);
        // This command never adds a row to the fixed source corpus.
        row["corpus_credit"] = json!(false);
        let (status, code) = match self.outcome {
            Outcome::Proved => ("proved", 0),
            Outcome::RefutedAtExcludedSuccessor => ("refuted-at-excluded-successor", 1),
            Outcome::Refuted => ("refuted", 1),
            Outcome::SafetyOnly | Outcome::Incomplete => ("incomplete", 15),
            Outcome::Error => ("error", 150),
        };
        row["status"] = json!(status);
        let mut checked = Vec::new();
        if code == 0 {
            checked.extend(receipt.requested.iter());
        } else if matches!(self.outcome, Outcome::SafetyOnly) {
            // Projected claims cover safety. Only include inductive predicates or
            // step properties when the audited claim actually covered them.
            checked.extend(receipt.base_safety.iter());
            if receipt.inductive_checked {
                checked.extend(receipt.inductive.iter());
            }
            if receipt.steps_checked {
                checked.extend(receipt.steps.iter());
            }
        }
        row["checked"] = json!(checked);
        row["proved_scope"] = json!((code == 0).then_some(receipt.proof.scope));
        row["result"] = self.result.clone();
        if json {
            if let Some(proof) = self.conditional_recurrence {
                row["conditional_recurrence"] = json!(proof);
            }
            println!("{row}");
        } else {
            print!("{}: {status} (experimental)", receipt.model);
            if let Some(proof) = self.conditional_recurrence {
                print!(" | {proof}");
            }
            println!();
            print!("{}", scope::summary(&receipt.proof));
            println!(
                "requested: {}  constraints: {:?}",
                receipt.requested.join(", "),
                receipt.constraints
            );
            if !checked.is_empty() {
                println!(
                    "checked: {}",
                    checked.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
                );
            }
            if let Some(why) = self.result["reason"].as_str() {
                println!("{why}");
            } else {
                println!("{}", self.result);
            }
        }
        code
    }
}

fn fixed(reply: Reply, trace: Option<Value>, receipt: &mut Receipt) -> Answer {
    receipt.request = Some(reply.sent.clone());
    let proof = &mut receipt.proof;
    let (engine, outcome) = match &reply.result {
        Disposition::VerifiedFull { engine, .. }
        | Disposition::VerifiedFullConstrained { engine, .. } => (engine, Outcome::Proved),
        Disposition::VerifiedProjected { engine, .. } => (engine, Outcome::SafetyOnly),
        Disposition::RefutedAtExcludedSuccessor { engine, .. } => {
            (engine, Outcome::RefutedAtExcludedSuccessor)
        }
        Disposition::Refuted { engine, .. } => (engine, Outcome::Refuted),
        Disposition::Unverified { reason, .. } => return Answer::open(reason.clone()),
        Disposition::AssumptionsChecked { .. } | Disposition::AssumptionsRefuted { .. } => {
            return Answer::open("assumptions alone give no state proof");
        }
    };
    proof.method = match engine {
        Engine::Induction => "induction",
        Engine::Finite => "finite",
    };
    if let Some(scope) = reply.result.claimed().and_then(|c| c.scope) {
        proof.omissions.extend(scope.omitted.iter().map(|(k, i)| format!("{k}@{i}")));
        proof.omissions.extend(scope.pending.iter().map(|(i, _, _)| format!("refinement@{i}")));
    }
    receipt.steps_checked = reply.result.claimed().and_then(|c| c.steps).is_some();
    receipt.inductive_checked = !proof.omissions.iter().any(|s| s.starts_with("inductive@"));
    let mut result = reply.reported();
    if matches!(outcome, Outcome::Refuted | Outcome::RefutedAtExcludedSuccessor)
        && let Some(trace) = trace
    {
        result["witness"] = trace;
    }
    Answer { outcome, result, conditional_recurrence: reply.attested.conditional_recurrence }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct FamilyReply {
    request: String,
    axis: Axis,
    result: FamilyResult,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "outcome", rename_all = "lowercase", deny_unknown_fields)]
enum FamilyResult {
    Open {
        reason: String,
    },
    Safe {
        method: String,
        omissions: Vec<String>,
        inductive: Vec<String>,
        steps: Vec<String>,
        detail: String,
        cpu: f64,
        peak: f64,
    },
    Violation {
        method: String,
        omissions: Vec<String>,
        detail: String,
        cpu: f64,
        peak: f64,
        witness: Value,
    },
}

impl FamilyReply {
    fn read(bytes: &[u8], digest: &str, axis: &Axis) -> Result<FamilyResult> {
        let response: Self = serde_json::from_slice(bytes)?;
        ensure!(response.request == digest && &response.axis == axis, "family request drift");
        Ok(response.result)
    }
}

fn family(
    bytes: &[u8],
    digest: &str,
    axis: &Axis,
    receipt: &mut Receipt,
    expected_inductive: &[&str],
    expected_steps: &[&str],
) -> Result<Answer> {
    let response = FamilyReply::read(bytes, digest, axis)?;
    receipt.request = Some(digest.into());
    let proof = &mut receipt.proof;
    let (method, omissions, detail, cpu, peak, witness) =
        match response {
            FamilyResult::Open { reason } => return Ok(Answer::open(reason)),
            FamilyResult::Safe { method, omissions, inductive, steps, detail, cpu, peak } => {
                if omissions.iter().any(|o| o.starts_with("inductive@")) {
                    ensure!(inductive.is_empty(), "omitted inductive also claimed");
                } else {
                    ensure!(
                        inductive.len() == expected_inductive.len()
                            && inductive
                                .iter()
                                .zip(expected_inductive)
                                .all(|(name, full)| name.rsplit("::").next()
                                    == full.rsplit("::").next()),
                        "family inductive drift"
                    );
                    receipt.inductive_checked = true;
                }
                if omissions.iter().any(|o| o.starts_with("step_properties@")) {
                    ensure!(steps.is_empty(), "omitted step also claimed");
                } else {
                    ensure!(
                        steps.len() == expected_steps.len()
                            && steps
                                .iter()
                                .zip(expected_steps)
                                .all(|(name, full)| name.rsplit("::").next()
                                    == full.rsplit("::").next()),
                        "family step properties drift"
                    );
                    receipt.steps_checked = true;
                }
                (method, omissions, detail, cpu, peak, None)
            }
            FamilyResult::Violation { method, omissions, detail, cpu, peak, witness } => {
                ensure!(
                    axis.high.is_some()
                        && method == "induction"
                        && witness["trace"].as_array().is_some_and(|t| !t.is_empty())
                        && !witness["failure"].is_null(),
                    "invalid family witness"
                );
                (method, omissions, detail, cpu, peak, Some(witness))
            }
        };
    proof.method = match method.as_str() {
        "symbolic-preservation" => "symbolic-preservation",
        "cutoff-enumeration" if axis.high.is_none() && detail.contains("bound=") => {
            "cutoff-enumeration"
        }
        "induction" if axis.high.is_some() => "induction",
        _ => anyhow::bail!("family method drift"),
    };
    proof.omissions.extend(omissions);
    let incomplete = !proof.omissions.is_empty();
    let outcome = if witness.is_some() {
        Outcome::Refuted
    } else if incomplete {
        Outcome::SafetyOnly
    } else {
        Outcome::Proved
    };
    Ok(Answer {
        outcome,
        conditional_recurrence: None,
        result: json!({"detail":detail,"cpu_seconds":cpu,"peak_mb":peak,"witness":witness}),
    })
}

fn kernel(
    run: &Run,
    input: Entry<'_>,
    read: Model,
    axes: &[Axis],
    receipt: &mut Receipt,
    memory: u64,
) -> Result<Answer> {
    if receipt.proof.varying.is_empty() {
        let budget = FiniteBudget::new(LIMIT, memory);
        let (reply, trace) = match selected(run, input, read, budget, Value::Null, true, None) {
            Err(error) if error.to_string().starts_with("engine refused:") => {
                return Ok(Answer::open(error.to_string()));
            }
            other => other?,
        };
        return Ok(fixed(reply, trace, receipt));
    }
    let ([axis], [item]) = (axes, receipt.proof.varying.as_slice()) else {
        return Ok(Answer::open(
            "kernel requires one varying atom type or integer input, all other inputs fixed",
        ));
    };
    if item.kind == "type" && (axis.low != 1 || axis.high.is_some()) {
        return Ok(Answer::open("atom family currently requires every positive size (1..)"));
    }
    if item.kind == "const"
        && (admitted(&read.program, &item.name).is_none()
            || axis.high.is_none()
            || axis.low < 0
            || axis.high.is_some_and(|hi| hi < axis.low))
    {
        return Ok(Answer::open(format!(
            "{}: kernel needs a nonempty, nonnegative checked integer interval",
            item.name
        )));
    }
    for i in 0..read.program.model.refinements.len() {
        receipt.proof.omissions.push(format!("refinement@{i}"));
    }
    let request = json!({"graph":graph(input,&receipt.model)?,"model":receipt.model,"axis":axis});
    let (bytes, digest) = invoke(run, &request, "family.py", false)?;
    let expected_inductive: Vec<&str> =
        read.program.model.inductive.iter().map(|id| read.name(*id)).collect();
    family(&bytes, &digest, axis, receipt, &expected_inductive, &read.names())
}

// Remove exactly the selected bindings from the inheritance chain in memory.
// Re-lower, so derived expressions cannot retain the old assignment.
fn smt(
    input: Entry<'_>,
    mut ast: File,
    vary: &[Variation],
    receipt: &mut Receipt,
) -> Result<Answer> {
    if vary.iter().any(|v| v.bounds.is_some()) {
        return Ok(Answer::open("SMT overrides support bare names only"));
    }
    let mut at = Some(receipt.model.clone());
    while let Some(model) = at {
        let Some(m) = ast.items.iter_mut().find_map(|i| match i {
            Item::Model(m) if m.name.text == model => Some(m),
            _ => None,
        }) else {
            return Ok(Answer::open("cannot resolve model inheritance"));
        };
        m.entries.retain(|entry| match entry {
            ModelEntry::Atoms { ty: name, .. } | ModelEntry::Const { name, .. } => {
                !vary.iter().any(|v| v.name == name.text)
            }
            _ => true,
        });
        at = m.base.as_ref().map(|b| b.text.clone());
    }
    let loaded =
        match spock_types::load_parsed(&ast, input, Some(&receipt.model), Constants::Abstract) {
            Ok(loaded) => loaded,
            Err(diags) => {
                return Ok(Answer::open(diags.first().map_or("cannot open input", |d| &d.message)));
            }
        };
    let program = &loaded.program;
    let actual = scope::describe(program, &ast, input.source, &[]);
    ensure!(
        actual.fixed == receipt.proof.fixed
            && actual.varying.len() == receipt.proof.varying.len()
            && receipt
                .proof
                .varying
                .iter()
                .all(|v| actual.varying.iter().any(|u| u.name == v.name && u.kind == v.kind)),
        "SMT binding drift"
    );
    use sha2::{Digest as _, Sha256};
    let request = json!({"graph":graph(input,&receipt.model)?, "model":receipt.model, "varying":receipt.proof.varying});
    receipt.request = Some(format!("{:x}", Sha256::digest(serde_json::to_vec(&request)?)));
    receipt.proof.method = "induction";
    let report = spock_smt::prove(
        program,
        &spock_smt::ProveOptions { no_cache: true, ..Default::default() },
    );
    receipt.proof.omissions = spock_report::prove_unchecked(program, &report);
    if report.liveness.is_none() {
        receipt
            .proof
            .omissions
            .extend((0..program.model.fairness.len()).map(|i| format!("fairness@{i}")));
    }
    let outcome = match &report.outcome {
        spock_smt::ProveOutcome::Proved
            if report.proved > 0 && receipt.proof.omissions.is_empty() =>
        {
            Outcome::Proved
        }
        spock_smt::ProveOutcome::Error { .. } => Outcome::Error,
        _ => Outcome::Incomplete,
    };
    Ok(Answer { outcome, result: json!(report), conditional_recurrence: None })
}

fn execute(
    suite: &SuiteArgs,
    cloud: CloudTargetArgs,
    backend: Backend,
    vary: &[Variation],
    receipt: &mut Receipt,
) -> Result<Answer> {
    let [path] = suite.paths.as_slice() else {
        return Ok(Answer::open("one source file required"));
    };
    let Some(name) = suite.model.as_deref() else { return Ok(Answer::open("--model required")) };
    let path = path.to_str().ok_or_else(|| anyhow::anyhow!("expected UTF-8 path"))?;
    let source = std::fs::read_to_string(path)?;
    let root = SourceRoot::infer_on_disk(path)?;
    let input = Entry { path, source: &source, root: &root, files: &Disk };
    let ast = spock_syntax::parse(&source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let read = load_with(input, name, Constants::Abstract)?;
    let p = &read.program;
    receipt.proof = scope::describe(p, &ast, &source, &[]);
    receipt.proof.backend = if backend == Backend::Kernel { "kernel" } else { "smt" };
    receipt.proof.method = "none";
    let axes = match resolve(&mut receipt.proof, p, vary) {
        Ok(axes) => axes,
        Err(why) => return Ok(Answer::open(why)),
    };
    if p.model.assumptions_only {
        return Ok(Answer::open("assumptions alone give no state proof"));
    }
    receipt.constraints = spock_report::smt_assumed(p);
    receipt.base_safety.push("fault freedom".into());
    if p.model.deadlock {
        receipt.base_safety.push("deadlock freedom".into());
    }
    receipt.base_safety.extend(p.model.invariants.iter().map(|id| read.name(*id).to_owned()));
    for &id in &p.model.inductive {
        if !p.model.invariants.contains(&id) {
            let name = read.name(id).to_owned();
            if !receipt.inductive.contains(&name) {
                receipt.inductive.push(name);
            }
        }
    }
    receipt.steps.extend(read.names().into_iter().map(str::to_owned));
    receipt.requested.extend(receipt.base_safety.iter().cloned());
    receipt.requested.extend(receipt.inductive.iter().cloned());
    receipt.requested.extend(receipt.steps.iter().cloned());
    receipt.requested.extend(p.model.properties.iter().map(|v| v.name.clone()));
    receipt.requested.extend((0..p.model.fairness.len()).map(|i| format!("fairness@{i}")));
    receipt.requested.extend((0..p.model.refinements.len()).map(|i| format!("refinement@{i}")));
    if !matches!(suite.resolve_target(cloud), Ok(Target::Local)) {
        return Ok(Answer::open("experimental proof requires --local"));
    }
    let mut schema = crate::Cli::command();
    let matches = schema.try_get_matches_from_mut(std::env::args_os())?;
    let args =
        matches.subcommand_matches("prove").ok_or_else(|| anyhow::anyhow!("missing prove"))?;
    let options =
        schema.find_subcommand("prove").ok_or_else(|| anyhow::anyhow!("missing prove command"))?;
    for arg in options.get_arguments() {
        let id = arg.get_id();
        if args.value_source(id.as_str()) == Some(ValueSource::CommandLine)
            && !matches!(
                id.as_str(),
                "model"
                    | "paths"
                    | "local"
                    | "json"
                    | "backend"
                    | "vary"
                    | "no_cache"
                    | "ignore_expect"
            )
        {
            return Ok(Answer::open(format!("incompatible option {id}")));
        }
    }
    if backend == Backend::Smt {
        return smt(input, ast, vary, receipt);
    }
    let limits = Limits::PROVE;
    let interrupted = receipt.clone();
    let json = suite.json;
    let run = Run::begin(limits, move |why| i32::from(Answer::open(why).emit(&interrupted, json)))?;
    let answer = kernel(&run, input, read, &axes, receipt, limits.memory);
    if let Err(why) = run.finish() {
        return Ok(Answer::open(why));
    }
    answer
}

pub(crate) fn run(
    suite: SuiteArgs,
    cloud: CloudTargetArgs,
    backend: Option<Backend>,
    vary: Vec<Variation>,
) -> ExitCode {
    let backend = backend.unwrap_or(Backend::Kernel);
    let mut receipt = Receipt {
        proof: ProofScope {
            scope: Scope::Instance,
            backend: if backend == Backend::Kernel { "kernel" } else { "smt" },
            method: "none",
            varying: Vec::new(),
            fixed: BTreeMap::new(),
            assumptions: Vec::new(),
            omissions: Vec::new(),
        },
        model: suite.model.clone().unwrap_or_default(),
        requested: Vec::new(),
        base_safety: Vec::new(),
        inductive: Vec::new(),
        steps: Vec::new(),
        inductive_checked: false,
        steps_checked: false,
        constraints: Vec::new(),
        request: None,
    };
    let answer =
        execute(&suite, cloud, backend, &vary, &mut receipt).unwrap_or_else(Answer::failed);
    ExitCode::from(answer.emit(&receipt, suite.json))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_evidence_for_another_source_domain_or_anchor() {
        let axis = || Axis { name: "count".into(), low: 0, high: Some(17), unset: false };
        let reply = FamilyReply {
            request: "requested".into(),
            axis: axis(),
            result: FamilyResult::Safe {
                method: "induction".into(),
                omissions: vec![],
                inductive: vec![],
                steps: vec![],
                detail: "safety".into(),
                cpu: 0.1,
                peak: 12.0,
            },
        };
        let bytes = serde_json::to_vec(&reply).unwrap();
        assert!(FamilyReply::read(&bytes, "requested", &axis()).is_ok());
        assert!(FamilyReply::read(&bytes, "changed", &axis()).is_err());
        for other in [
            Axis { low: 1, ..axis() },
            Axis { high: None, ..axis() },
            Axis { high: Some(18), ..axis() },
            Axis { name: "other".into(), ..axis() },
            Axis { unset: true, ..axis() },
        ] {
            assert!(FamilyReply::read(&bytes, "requested", &other).is_err(), "{other:?}");
        }
    }

    #[test]
    fn omitted_inductive_stays_incomplete_and_requires_matching_claim_when_covered() {
        let axis = Axis { name: "Key".into(), low: 1, high: None, unset: false };
        let make_receipt = || Receipt {
            proof: ProofScope {
                scope: Scope::Every,
                backend: "kernel",
                method: "none",
                varying: Vec::new(),
                fixed: BTreeMap::new(),
                assumptions: Vec::new(),
                omissions: Vec::new(),
            },
            model: "pair".into(),
            requested: vec!["fault freedom".into(), "State::bad".into()],
            base_safety: vec!["fault freedom".into()],
            inductive: vec!["State::bad".into()],
            steps: Vec::new(),
            inductive_checked: false,
            steps_checked: false,
            constraints: Vec::new(),
            request: None,
        };
        let omitted = FamilyReply {
            request: "req".into(),
            axis: Axis { name: "Key".into(), low: 1, high: None, unset: false },
            result: FamilyResult::Safe {
                method: "symbolic-preservation".into(),
                omissions: vec!["inductive@3".into()],
                inductive: vec![],
                steps: vec![],
                detail: "symbolic-preservation (control cases=1)".into(),
                cpu: 0.1,
                peak: 12.0,
            },
        };
        let mut receipt = make_receipt();
        let ans = family(
            &serde_json::to_vec(&omitted).unwrap(),
            "req",
            &axis,
            &mut receipt,
            &["State::bad"],
            &[],
        )
        .unwrap();
        assert!(matches!(ans.outcome, Outcome::SafetyOnly));
        assert!(!receipt.inductive_checked);
        assert_eq!(receipt.proof.omissions, vec!["inductive@3"]);

        let forged = FamilyReply {
            request: "req".into(),
            axis: Axis { name: "Key".into(), low: 1, high: None, unset: false },
            result: FamilyResult::Safe {
                method: "symbolic-preservation".into(),
                omissions: vec![],
                inductive: vec![],
                steps: vec![],
                detail: "symbolic-preservation (control cases=1)".into(),
                cpu: 0.1,
                peak: 12.0,
            },
        };
        let mut receipt = make_receipt();
        assert!(
            family(
                &serde_json::to_vec(&forged).unwrap(),
                "req",
                &axis,
                &mut receipt,
                &["State::bad"],
                &[],
            )
            .is_err()
        );

        let covered = FamilyReply {
            request: "req".into(),
            axis: Axis { name: "Key".into(), low: 1, high: None, unset: false },
            result: FamilyResult::Safe {
                method: "symbolic-preservation".into(),
                omissions: vec![],
                inductive: vec!["bad".into()],
                steps: vec![],
                detail: "symbolic-preservation (control cases=1)".into(),
                cpu: 0.1,
                peak: 12.0,
            },
        };
        let mut receipt = make_receipt();
        let ans = family(
            &serde_json::to_vec(&covered).unwrap(),
            "req",
            &axis,
            &mut receipt,
            &["State::bad"],
            &[],
        )
        .unwrap();
        assert!(matches!(ans.outcome, Outcome::Proved));
        assert!(receipt.inductive_checked);
    }
}
