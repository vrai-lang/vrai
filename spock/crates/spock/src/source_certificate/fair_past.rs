//! Experimental fair past is a separate, all-or-nothing source claim.
//! Keep it out of the fallback, projection and expectation-grade routes.
use crate::CheckArgs;
use crate::source_certificate::{
    FRONTEND, FiniteBudget, LIMIT, Lasso, Place, Steps, check_options, emit, grade, graph, load,
    profile,
    run_limits::{Limits, Run},
};
use anyhow::{Context, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use spock_engine::{Ending, Options, Outcome};
use spock_types::{Entry, SourceRoot};
use std::process::{Command, ExitCode, Stdio};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    statement: String,
    request: String,
    model: String,
    status: String,
    duties: Duties,
    prefix: Option<Vec<Value>>,
    at: Option<usize>,
    lasso: Option<Lasso>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Duties {
    name: String,
    property: Place,
    written: Vec<Place>,
    instances: Vec<Instance>,
    invariants: Vec<usize>,
    steps: Option<Steps>,
    refinements: Vec<Place>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Instance {
    clause: Place,
    strong: bool,
    names: Vec<String>,
    values: Vec<Value>,
}

impl Duties {
    fn covers_fairness(&self, clauses: &[spock_ir::Fairness]) -> bool {
        let Some(first) = self.written.first() else { return false };
        if self.written.len() != clauses.len() {
            return false;
        }
        let mut groups = self.instances.chunk_by(|a, b| a.clause == b.clause);
        for (index, (place, clause)) in self.written.iter().zip(clauses).enumerate() {
            let Some(group) = groups.next() else { return false };
            let arity = clause.binders.len();
            if place.position != first.position
                || place.index != index
                || (arity == 0 && group.len() != 1)
                || group.iter().any(|i| {
                    i.clause != *place
                        || i.strong != clause.strong
                        || i.names.len() != arity
                        || i.values.len() != arity
                })
            {
                return false;
            }
        }
        groups.next().is_none()
    }
}

fn check(args: &CheckArgs, run: &Run) -> anyhow::Result<(Value, u8)> {
    check_options(true)?;
    ensure!(
        !args.experimental_allow_projection
            && !args.experimental_expectation_grade
            && args.experimental_source_hint.is_none(),
        "fair past requires the complete, unhinted model"
    );
    let [file] = args.suite.paths.as_slice() else { anyhow::bail!("one source file required") };
    let path = file.to_str().context("expected UTF-8 path")?;
    let model = args.suite.model.as_deref().context("--model required")?;
    let source = std::fs::read_to_string(file)?;
    let root = SourceRoot::infer_on_disk(path)?;
    // The compiler and the AST exporter must read the very same imports.
    let files = grade::Imports::default();
    let input = Entry { path, source: &source, root: &root, files: &files };
    let read = load(input, model)?;
    let program = &read.program;
    let [index] = read.properties()[..] else { anyhow::bail!("expected one source property") };
    let name = &program.model.properties.get(index).context("missing source property")?.name;
    let limit = args.experimental_source_limit.map_or(LIMIT, |n| n.get());
    let budget = FiniteBudget::new(limit, args.experimental_source_memory);
    let options = Options {
        workers: 1,
        progress: false,
        max_distinct: Some(u64::try_from(limit)?),
        max_memory_bytes: Some(budget.memory),
        ..Options::default()
    };
    let report = spock_engine::check_fair_past(program, &options);
    budget.check_memory(&report.outcome)?;
    ensure!(report.unchecked.is_empty(), "ordinary fair past refused: {:?}", report.outcome);
    let (status, code) = match &report.outcome {
        Outcome::Ok => ("verified-full", 0),
        Outcome::TemporalViolated { ending: Ending::Prefix, name: found, trace }
            if found == name && !trace.is_empty() =>
        {
            ("refuted", 1)
        }
        other => anyhow::bail!("ordinary fair past refused: {other:?}"),
    };
    let engine: Value =
        serde_json::from_str(&spock_report::json::report(path, program, &report, None))?;
    let strengths = read.strengths();
    let request = serde_json::to_vec(&json!({
        "model": model, "graph": graph(input, model)?, "limit": limit,
        "engine": engine, "strengths": strengths, "name": name
    }))?;
    let mut checker = Command::new("python3");
    checker
        .args(["-I", "-B", &format!("{FRONTEND}/cli/check.py"), "--fair-past"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let output = run.output(&mut checker, &request)?;
    ensure!(output.status.success(), "source checker failed");
    let dir = checker
        .get_envs()
        .find_map(|(key, value)| (key == "TMPDIR").then_some(value).flatten())
        .context("missing private audit directory")?;
    let audited = std::path::Path::new(dir).join("fair-past/audited.json");
    ensure!(
        audited.is_file() && std::fs::read(audited)? == output.stdout,
        "missing or changed fair past audit: {}",
        String::from_utf8_lossy(&output.stdout)
    );
    let receipt: Receipt = serde_json::from_slice(&output.stdout)?;
    let d = &receipt.duties;
    ensure!(
        receipt.statement == "FairPastStatementV11.Claim"
            && receipt.request == format!("{:x}", Sha256::digest(&request))
            && receipt.model == model
            && receipt.status == status
            && &d.name == name
            && d.property.index == 0
            && d.covers_fairness(&program.model.fairness)
            && d.refinements.len() == read.requests.len()
            && d.invariants.len() == program.model.invariants.len()
            && d.steps.as_ref().map_or(0, |s| s.names.len()) == read.listed().len(),
        "fair past request drift"
    );
    match (code, receipt.prefix, receipt.at, receipt.lasso) {
        (0, None, None, None) => {}
        (1, Some(prefix), Some(n), Some(lasso)) => {
            let trace = engine["trace"].as_array().context("missing ordinary trace")?;
            ensure!(
                !prefix.is_empty()
                    && n == prefix.len() - 1
                    && prefix.iter().eq(trace.iter().map(|step| &step["state"]))
                    && lasso.states.starts_with(&prefix)
                    && lasso.closes(),
                "fair past prefix drift"
            );
        }
        _ => anyhow::bail!("fair past outcome drift"),
    }
    let audit: Value = serde_json::from_slice(&output.stdout)?;
    Ok((
        json!({"status": status, "engine": "finite", "semantics": "v1.1",
               "ordinary": engine, "receipt": audit}),
        code,
    ))
}

fn record(model: Option<&str>, result: Value) -> Value {
    json!({"experimental":true,"unsigned":true,"profile":profile(),"model":model,"result":result})
}

fn refuse(model: Option<&str>, reason: String) -> (Value, u8) {
    (record(model, json!({"status":"unverified","reason":reason})), 150)
}

pub(super) fn run(args: &CheckArgs, limits: Limits) -> ExitCode {
    let selected = args.suite.model.clone();
    let model = args.suite.model.as_deref();
    let stop = move |why| i32::from(emit(refuse(selected.as_deref(), why)));
    let result = match Run::begin(limits, stop) {
        Ok(run) => {
            let reply = check(args, &run);
            match run.finish() {
                Err(reason) => refuse(model, reason),
                Ok(()) => match reply {
                    Ok((result, code)) => (record(model, result), code),
                    Err(e) => refuse(model, e.to_string()),
                },
            }
        }
        Err(reason) => refuse(model, reason.to_string()),
    };
    ExitCode::from(emit(result))
}
