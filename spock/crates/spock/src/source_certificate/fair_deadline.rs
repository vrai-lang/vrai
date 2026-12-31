//! F0030. Freeze the request and the independent ordinary observation before
//! search. Neither a well-formed prefix nor agreement here proves a deadline.
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use spock_engine::{Ending, State};
use std::num::NonZeroUsize;

use crate::fair_deadline::{self as engine, PropertyOccurrence};
use crate::source_certificate::{Lasso, Steps, graph, named_state, profile, run_limits::Limits};
use anyhow::{Context, ensure};
use serde_json::{Value, json};
use spock_types::{Disk, Entry, SourceRoot};
use std::io::Write;
use std::process::ExitCode;

#[derive(Debug, PartialEq, Eq)]
enum Refusal {
    Unsupported(String),
    Exhausted(String),
    Invalid(String),
    Fault(String),
    Unverified,
    Killed,
    Malformed,
    WrongExit { expected: i32, actual: i32 },
    File,
    Digest,
    Model,
    Limits,
    OtherProperty,
    Occurrence,
    NotPrefix,
    Initial,
    Length,
    History,
    Cut,
    Outcome,
}

#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct Parameters {
    file: String,
    sha256: String,
    model: String,
    limit: NonZeroUsize,
    cap: usize,
    work: usize,
    name: String,
    bound: u32,
    entry: [u32; 2],
    strengths: Vec<bool>,
    property: PropertyOccurrence,
}

#[derive(Debug, Serialize)]
struct Request<'a> {
    #[serde(skip)]
    source: &'a str,
    #[serde(skip)]
    program: spock_ir::Program,
    #[serde(flatten)]
    parameters: Parameters,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Output {
    file: String,
    model: String,
    outcome: Outcome,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Outcome {
    Ok,
    Property { name: String, witness: Witness },
    Unsupported { message: String },
    Resource { message: String },
    Invalid { message: String },
    Fault { message: String },
    Unverified,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    property: PropertyOccurrence,
    history: Vec<State>,
    ending: Ending,
    back_to: Option<usize>,
    t: usize,
    far: usize,
}

// The only constructors of a selection are below. The request owns the
// occurrence even on success, where the ordinary command emits no name.
#[derive(Debug)]
struct Selection<'a> {
    request: &'a Request<'a>,
    exit: i32,
    ordinary: Ordinary,
}

#[derive(Debug)]
enum Ordinary {
    Holds,
    Refuted(Miss),
}

#[derive(Debug)]
struct Miss {
    history: Vec<State>,
    t: usize,
    far: usize,
}

impl Miss {
    fn prefix(&self) -> (&[State], usize, usize) {
        (&self.history, self.t, self.far)
    }
}

// The ordinary serializer emits named fields, including nulls. Serde alone
// also accepts positional records, absent Options and extra nested fields.
fn strict<T: DeserializeOwned + Serialize>(bytes: &[u8]) -> Result<T, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::Malformed)?;
    spock_types::check_no_duplicate_json_keys(text).map_err(|_| Refusal::Malformed)?;
    let parsed: T = serde_json::from_str(text).map_err(|_| Refusal::Malformed)?;
    let original: serde_json::Value = serde_json::from_str(text).map_err(|_| Refusal::Malformed)?;
    if serde_json::to_value(&parsed).map_err(|_| Refusal::Malformed)? != original {
        return Err(Refusal::Malformed);
    }
    Ok(parsed)
}

impl<'a> Request<'a> {
    /// Pass the original file contents, also used to export the parser graph.
    fn read(
        file: &str,
        source: &'a str,
        model: &str,
        limit: NonZeroUsize,
    ) -> Result<Self, Refusal> {
        let (program, property) =
            engine::load(source, file, model).map_err(Refusal::Unsupported)?;
        let query = program.model.properties.first().ok_or(Refusal::OtherProperty)?;
        let (_, _, bound) =
            spock_engine::fair_deadline::query(&program).ok_or(Refusal::OtherProperty)?;
        let parameters = Parameters {
            bound,
            entry: [query.span.lo, query.span.hi],
            strengths: program.model.fairness.iter().map(|c| c.strong).collect(),
            file: file.to_owned(),
            sha256: format!("{:x}", Sha256::digest(source.as_bytes())),
            model: model.to_owned(),
            limit,
            // Match the ordinary history and replay ceilings, independent
            // of the caller's distinct-state limit.
            cap: 1_000_000,
            work: 8_000_000,
            name: query.name.clone(),
            property,
        };
        Ok(Self { source, program, parameters })
    }

    fn source(&self) -> &'a str {
        self.source
    }

    /// Check a transported copy against the local input. Never adopt its limits.
    fn check_request(&self, bytes: &[u8]) -> Result<(), Refusal> {
        let other: Parameters = strict(bytes)?;
        let p = &self.parameters;
        if p.file != other.file {
            return Err(Refusal::File);
        }
        if p.sha256 != other.sha256 {
            return Err(Refusal::Digest);
        }
        if p.model != other.model {
            return Err(Refusal::Model);
        }
        if (p.limit, p.cap, p.work) != (other.limit, other.cap, other.work) {
            return Err(Refusal::Limits);
        }
        if p.name != other.name
            || p.bound != other.bound
            || p.entry != other.entry
            || p.strengths != other.strengths
        {
            return Err(Refusal::OtherProperty);
        }
        if p.property != other.property {
            return Err(Refusal::Occurrence);
        }
        Ok(())
    }

    /// Use status.code() and stdout from the same ordinary invocation.
    fn select(&self, code: Option<i32>, stdout: &[u8]) -> Result<Selection<'_>, Refusal> {
        let actual = code.ok_or(Refusal::Killed)?;
        let output: Output = strict(stdout)?;
        let p = &self.parameters;
        if output.file != p.file {
            return Err(Refusal::File);
        }
        if output.model != p.model {
            return Err(Refusal::Model);
        }
        let expected = match output.outcome {
            Outcome::Ok => 0,
            Outcome::Property { .. } => 1,
            Outcome::Resource { .. } => spock_engine::report::BUDGET_STOP,
            _ => 150,
        };
        if actual != expected {
            return Err(Refusal::WrongExit { expected, actual });
        }
        let ordinary = match output.outcome {
            Outcome::Unsupported { message } => return Err(Refusal::Unsupported(message)),
            Outcome::Resource { message } => return Err(Refusal::Exhausted(message)),
            Outcome::Invalid { message } => return Err(Refusal::Invalid(message)),
            Outcome::Fault { message } => return Err(Refusal::Fault(message)),
            Outcome::Unverified => return Err(Refusal::Unverified),
            Outcome::Ok => Ordinary::Holds,
            Outcome::Property { name, witness } => {
                if name != p.name {
                    return Err(Refusal::OtherProperty);
                }
                if witness.property != p.property {
                    return Err(Refusal::Occurrence);
                }
                if witness.ending != Ending::Prefix || witness.back_to.is_some() {
                    return Err(Refusal::NotPrefix);
                }
                let Witness { history, t, far, .. } = witness;
                if t.checked_add(far).and_then(|n| n.checked_add(1)) != Some(history.len()) {
                    return Err(Refusal::Length);
                }
                if history.len() > p.cap || history.len() > p.work {
                    return Err(Refusal::Exhausted("deadline prefix exceeds limits".into()));
                }
                if history.first().is_none_or(|s| s.action.is_some() || !s.args.is_empty()) {
                    return Err(Refusal::Initial);
                }
                Ordinary::Refuted(Miss { history, t, far })
            }
        };
        Ok(Selection { request: self, exit: actual, ordinary })
    }
}

impl Selection<'_> {
    fn observation(&self) -> (i32, &Ordinary) {
        (self.exit, &self.ordinary)
    }

    /// A second valid cut, including at an equal state, is a different selection.
    fn confirm(&self, request: &[u8], code: Option<i32>, stdout: &[u8]) -> Result<(), Refusal> {
        self.request.check_request(request)?;
        match (&self.ordinary, self.request.select(code, stdout)?.ordinary) {
            (Ordinary::Holds, Ordinary::Holds) => Ok(()),
            (Ordinary::Refuted(a), Ordinary::Refuted(b)) => {
                if a.history != b.history {
                    return Err(Refusal::History);
                }
                if (a.t, a.far) != (b.t, b.far) {
                    return Err(Refusal::Cut);
                }
                Ok(())
            }
            _ => Err(Refusal::Outcome),
        }
    }
}

impl Request<'_> {
    fn observe(&self, memory: u64) -> anyhow::Result<(u8, String)> {
        let p = &self.parameters;
        let options = spock_engine::Options {
            workers: 1,
            progress: false,
            max_distinct: Some(u64::try_from(p.limit.get())?),
            max_memory_bytes: Some(memory),
            ..spock_engine::Options::exact()
        };
        Ok(engine::observe(&p.file, &p.model, &self.program, p.property, &options)?)
    }

    fn graph(&self) -> anyhow::Result<Value> {
        let p = &self.parameters;
        let root = SourceRoot::infer_on_disk(&p.file)?;
        let input = Entry { path: &p.file, source: self.source(), root: &root, files: &Disk };
        let mut g = graph(input, &p.model)?;
        // Origin.written requires the successful local load marker for this
        // model. No translated program or other model's verdict is exported.
        g["lowered"] = json!({(p.model.as_str()): null});
        Ok(g)
    }

    fn unchanged(&self) -> anyhow::Result<()> {
        ensure!(
            std::fs::read(&self.parameters.file)? == self.source.as_bytes(),
            "deadline source changed after ordinary search"
        );
        Ok(())
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    request: String,
    evidence: String,
    statement: String,
    model: String,
    status: String,
    duties: Duties,
    miss: Option<Extension>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Duties {
    name: String,
    property: PropertyOccurrence,
    entry: [u32; 2],
    bound: u32,
    predicates: [usize; 2],
    written: Vec<PropertyOccurrence>,
    instances: Vec<Instance>,
    invariants: Vec<usize>,
    steps: Option<Steps>,
    refinements: Vec<PropertyOccurrence>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Instance {
    clause: PropertyOccurrence,
    strong: bool,
    names: Vec<String>,
    values: Vec<Value>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Extension {
    prefix: Vec<Value>,
    t: usize,
    far: usize,
    lasso: Lasso,
}

impl Selection<'_> {
    fn states(&self) -> anyhow::Result<Vec<Value>> {
        let Ordinary::Refuted(miss) = &self.ordinary else { return Ok(vec![]) };
        let program = &self.request.program;
        let count = program.state_fields().len();
        miss.history
            .iter()
            .map(|state| {
                ensure!(state.fields.len() == count, "deadline state arity");
                let named = named_state(program, state);
                ensure!(
                    named.as_object().is_some_and(|m| m.len() == count),
                    "duplicate state field"
                );
                Ok(named)
            })
            .collect()
    }

    fn release(&self, bytes: &[u8], digest: &str, states: &[Value]) -> anyhow::Result<Receipt> {
        let receipt: Receipt =
            strict(bytes).map_err(|_| anyhow::anyhow!("malformed deadline audit"))?;
        let p = &self.request.parameters;
        let model = &self.request.program.model;
        let d = &receipt.duties;
        ensure!(
            receipt.statement == "FairDeadlineStatementV11.Claim"
                && receipt.request == digest
                && receipt.model == p.model
                && d.name == p.name
                && d.property == p.property
                && d.entry == p.entry
                && d.bound == p.bound
                && d.predicates[0] != d.predicates[1]
                && d.invariants.len() == model.invariants.len()
                && d.refinements.len() == model.refinements.len(),
            "deadline request drift"
        );
        // Lowering appends one generated step per refinement. Check only the written
        // count here. Lean checks names, order, position and absent versus empty.
        ensure!(
            model.step_properties.len().checked_sub(model.refinements.len())
                == Some(d.steps.as_ref().map_or(0, |s| s.names.len())),
            "deadline step count drift"
        );
        let first = d.written.first().context("missing deadline fairness")?;
        ensure!(d.written.len() == model.fairness.len(), "missing deadline clause");
        let mut groups = d.instances.chunk_by(|a, b| a.clause == b.clause);
        for (index, (place, clause)) in d.written.iter().zip(&model.fairness).enumerate() {
            let group = groups.next().context("missing deadline instances")?;
            let arity = clause.binders.len();
            ensure!(
                place.position == first.position
                    && place.index == index
                    && (arity != 0 || group.len() == 1)
                    && group.iter().all(|i| i.clause == *place
                        && i.strong == clause.strong
                        && i.names.len() == arity
                        && i.values.len() == arity),
                "deadline fairness drift"
            );
        }
        ensure!(groups.next().is_none(), "extra deadline instances");
        match (self.observation(), &receipt.miss, receipt.status.as_str()) {
            ((0, Ordinary::Holds), None, "verified-full") => {}
            ((1, Ordinary::Refuted(miss)), Some(ext), "refuted") => {
                let (_, t, far) = miss.prefix();
                ensure!(
                    (ext.t, ext.far) == (t, far)
                        && ext.prefix == states
                        && ext.lasso.closes()
                        && ext.lasso.states.starts_with(states),
                    "deadline prefix or cut drift"
                );
            }
            _ => anyhow::bail!("deadline outcome drift"),
        }
        Ok(receipt)
    }
}

fn refuse(mut out: impl Write, model: Option<&str>, reason: String) -> u8 {
    let record = json!({
        "experimental": true, "unsigned": true, "profile": profile(), "model": model,
        "result": {"status": "unverified", "reason": reason}
    });
    // The watcher holds the run lock. A broken pipe must not unwind past its exit.
    let _ = writeln!(out, "{record}");
    crate::SPEC_ERROR
}

pub(super) fn run(args: &crate::CheckArgs, limits: Limits) -> ExitCode {
    match validator::validate(args, limits) {
        Ok(verdict) => verdict.write(),
        Err(why) => ExitCode::from(refuse(
            std::io::stdout().lock(),
            args.suite.model.as_deref(),
            why.to_string(),
        )),
    }
}

mod validator {
    use crate::CheckArgs;
    use crate::source_certificate::fair_deadline::{Output, Receipt, Request, refuse};
    use crate::source_certificate::{
        FRONTEND, FiniteBudget, LIMIT, allowed_options, profile,
        run_limits::{Limits, Run},
    };
    use anyhow::{Context, ensure};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::io::Write;
    use std::num::NonZeroUsize;
    use std::process::{Command, ExitCode, Stdio};

    struct Evidence {
        ordinary: Output,
        receipt: Receipt,
    }

    /// Rust bound the selected observation to the audited receipt and proof digest,
    /// rechecked the input and finished the run successfully. One consuming writer
    /// delivers the experimental, unsigned result and exit together. Independent
    /// replay (#2050) and detecting other writers (#2051) remain separate. Finish
    /// checks time, but cannot detect signals or memory spikes between watcher ticks.
    #[must_use]
    pub(super) struct VerifiedVerdict {
        evidence: Evidence,
    }

    pub(super) fn validate(args: &CheckArgs, limits: Limits) -> anyhow::Result<VerifiedVerdict> {
        let model = args.suite.model.clone();
        let run = Run::begin(limits, move |why| {
            i32::from(refuse(std::io::stdout().lock(), model.as_deref(), why))
        })?;
        let evidence = check(args, &run);
        // Clean up on either check result. A late limit takes precedence over both.
        run.finish().map_err(anyhow::Error::msg)?;
        Ok(VerifiedVerdict { evidence: evidence? })
    }

    fn check(args: &CheckArgs, run: &Run) -> anyhow::Result<Evidence> {
        allowed_options(|id| matches!(id, "experimental_fair_deadline" | "json"))?;
        let [file] = args.suite.paths.as_slice() else { anyhow::bail!("one source file required") };
        let path = file.to_str().context("expected UTF-8 path")?;
        let model = args.suite.model.as_deref().context("--model required")?;
        let source = std::fs::read_to_string(file)?;
        let limit =
            args.experimental_source_limit.or(NonZeroUsize::new(LIMIT)).context("missing limit")?;
        let req = Request::read(path, &source, model, limit)
            .map_err(|e| anyhow::anyhow!("deadline input refused: {e:?}"))?;
        let graph = req.graph()?;
        let budget = FiniteBudget::new(limit.get(), args.experimental_source_memory);
        let (code, stdout) = req.observe(budget.memory)?;
        let selected = req
            .select(Some(code.into()), stdout.as_bytes())
            .map_err(|e| anyhow::anyhow!("ordinary deadline refused: {e:?}"))?;
        let states = selected.states()?;
        let ordinary: Output = serde_json::from_str(&stdout)?;
        let request = serde_json::to_vec(&json!({
            "parameters": req, "graph": graph, "exit": code, "ordinary": ordinary, "states": states
        }))?;
        let digest = format!("{:x}", Sha256::digest(&request));
        let mut checker = Command::new("python3");
        checker
            .args(["-I", "-B", &format!("{FRONTEND}/cli/check.py"), "--fair-deadline"])
            .env("SPOCK_DEADLINE_SHA256", &digest)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped());
        let output = run.output(&mut checker, &request)?;
        ensure!(output.status.success(), "deadline checker stopped");
        let dir = checker
            .get_envs()
            .find_map(|(k, v)| (k == "TMPDIR").then_some(v).flatten())
            .context("missing private audit directory")?;
        let job = std::path::Path::new(dir).join("fair-deadline");
        let audit = job.join("audited.json");
        if !audit.is_file() {
            let reply: Value = serde_json::from_slice(&output.stdout)?;
            anyhow::bail!(
                "deadline not audited: {}",
                reply["reason"].as_str().unwrap_or("missing audit")
            );
        }
        ensure!(
            !audit.is_symlink() && std::fs::read(audit)? == output.stdout,
            "changed deadline audit"
        );
        // Check again across the process boundary, after the checker has exited.
        let mut files = std::collections::BTreeSet::from([
            "input.json",
            "graph.json",
            "selection.json",
            "history.json",
            "due.json",
            "audited.json",
            "request",
            "evidence",
            "costs.jsonl",
            "FairDuePropose.lean",
            "FairDuePropose.log",
            "FairDueReview.lean",
            "FairDueReview.log",
            "FairDueReview.olean",
            "FairDueConfirm.lean",
            "FairDueConfirm.log",
            "FairDueConfirm.olean",
        ]);
        for entry in std::fs::read_dir(&job)? {
            let entry = entry?;
            ensure!(
                entry.file_type()?.is_file()
                    && entry.file_name().to_str().is_some_and(|name| files.remove(name)),
                "extra deadline evidence"
            );
        }
        ensure!(files.is_empty(), "missing deadline evidence");
        let frozen = std::fs::read(job.join("input.json"))?;
        ensure!(frozen == request, "changed deadline input");
        let sent: Value = serde_json::from_slice(&frozen)?;
        selected
            .confirm(
                &serde_json::to_vec(&sent["parameters"])?,
                sent["exit"].as_i64().and_then(|n| n.try_into().ok()),
                &serde_json::to_vec(&sent["ordinary"])?,
            )
            .map_err(|e| anyhow::anyhow!("deadline selection drift: {e:?}"))?;
        let receipt = selected.release(&output.stdout, &digest, &states)?;
        let proof = job.join("due.json");
        ensure!(
            std::fs::read_to_string(job.join("request"))? == digest
                && std::fs::read_to_string(job.join("evidence"))? == receipt.evidence
                && !proof.is_symlink()
                && receipt.evidence == format!("{:x}", Sha256::digest(std::fs::read(proof)?)),
            "changed deadline evidence"
        );
        req.unchanged()?;
        Ok(Evidence { ordinary, receipt })
    }

    impl VerifiedVerdict {
        pub(super) fn write(self) -> ExitCode {
            let Evidence { ordinary, receipt } = self.evidence;
            // Selection::release checked the miss against both status and ordinary exit.
            let (status, exit) = match receipt.miss {
                None => ("verified-full", ExitCode::SUCCESS),
                Some(_) => ("refuted", ExitCode::FAILURE),
            };
            let receipt = Receipt { status: status.into(), ..receipt };
            let record = json!({
                "experimental": true, "unsigned": true, "profile": profile(),
                "model": receipt.model,
                "result": {"status": status, "engine": "finite", "semantics": "v1.1",
                           "ordinary": ordinary, "receipt": receipt}
            });
            if writeln!(std::io::stdout().lock(), "{record}").is_err() {
                return ExitCode::from(crate::SPEC_ERROR);
            }
            exit
        }
    }
}

#[cfg(test)]
mod tests {
    //! Ordinary search and binding controls. The installed route runs separately.
    use super::{
        Duties, Extension, Instance, Lasso, Ordinary, Outcome, Output, PropertyOccurrence, Receipt,
        Refusal, Request, Selection, Steps, Witness, refuse,
    };
    use sha2::{Digest, Sha256};
    use spock_engine::Value;
    use std::num::NonZeroUsize;

    const DEADLINE: &str =
        concat!(env!("CARGO_MANIFEST_DIR"), "/../spock_types/tests/files/deadline.spock");
    const HANDSHAKE: &str =
        concat!(env!("CARGO_MANIFEST_DIR"), "/../spock_types/tests/files/deadline_handshake.spock");
    const BAD: &str = "deadline_bad";

    struct Observed {
        code: Option<i32>,
        stdout: Vec<u8>,
    }

    fn run(file: &str, model: &str, limit: usize) -> Observed {
        let source = std::fs::read_to_string(file).unwrap();
        let req = Request::read(file, &source, model, NonZeroUsize::new(limit).unwrap()).unwrap();
        let (code, output) = req.observe(8 << 30).unwrap();
        Observed { code: Some(code.into()), stdout: output.into_bytes() }
    }

    fn encode(value: &impl serde::Serialize) -> Vec<u8> {
        serde_json::to_vec(value).unwrap()
    }

    fn request<'a>(file: &str, source: &'a str, model: &str) -> Request<'a> {
        Request::read(file, source, model, NonZeroUsize::new(100).unwrap()).unwrap()
    }

    fn witness(output: &mut Output) -> &mut Witness {
        let Outcome::Property { witness, .. } = &mut output.outcome else {
            panic!("expected a miss")
        };
        witness
    }

    fn step_source(setting: &str) -> String {
        std::fs::read_to_string(DEADLINE)
            .unwrap()
            .replace(
                "impl State {",
                "impl State {
                    fn rises(self, next: State) -> Bool { self.n <= next.n }
                    fn bounded(self, next: State) -> Bool { self.n <= 2 && next.n <= 2 }
                    fn frozen(self) -> State { State { n: 0 } }",
            )
            .replace(
                "properties = [State::quick];",
                &format!("properties = [State::quick]; {setting}"),
            )
    }

    // Bind a typed audit to the real graph, observation and prefix. Exercise release
    // directly so an earlier byte comparison cannot be the reason for rejection.
    fn audit_for(selected: &Selection<'_>, stdout: &[u8], states: &[serde_json::Value]) -> Receipt {
        let req = selected.request;
        let p = &req.parameters;
        let ordinary: Output = serde_json::from_slice(stdout).unwrap();
        let request = encode(&serde_json::json!({
            "parameters": req, "graph": req.graph().unwrap(), "exit": selected.exit,
            "ordinary": ordinary, "states": states
        }));
        let clause = PropertyOccurrence { position: 2, index: 0 };
        let (from, to, _) = spock_engine::fair_deadline::query(&req.program).unwrap();
        let (status, miss) = match selected.observation() {
            (0, Ordinary::Holds) => ("verified-full", None),
            (1, Ordinary::Refuted(miss)) => {
                let (_, t, far) = miss.prefix();
                let lasso = Lasso { states: states.to_vec(), back: None };
                ("refuted", Some(Extension { prefix: states.to_vec(), t, far, lasso }))
            }
            other => panic!("unexpected observation {other:?}"),
        };
        Receipt {
            request: format!("{:x}", Sha256::digest(request)),
            evidence: "0".repeat(64),
            statement: "FairDeadlineStatementV11.Claim".into(),
            model: p.model.clone(),
            status: status.into(),
            duties: Duties {
                name: p.name.clone(),
                property: p.property,
                entry: p.entry,
                bound: p.bound,
                predicates: [from.index(), to.index()],
                written: vec![clause],
                instances: vec![Instance { clause, strong: false, names: vec![], values: vec![] }],
                invariants: vec![],
                steps: None,
                refinements: (0..req.program.model.refinements.len())
                    .map(|index| PropertyOccurrence { position: 5, index })
                    .collect(),
            },
            miss,
        }
    }

    fn assert_refusal(model: &str, error: anyhow::Error, reason: &str, case: &str) {
        let mut bytes = Vec::new();
        let exit = refuse(&mut bytes, Some(model), error.to_string());
        let out: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(exit, 150, "{case}");
        assert_eq!(out["result"]["status"], "unverified", "{case}");
        assert_eq!(out["result"]["reason"], reason, "{case}");
        assert!(out["result"].get("receipt").is_none(), "{case}");
    }

    // None for written means impossible lowering, distinct from a valid zero.
    fn check_listings(
        req: &Request<'_>,
        observed: &(u8, String),
        written: Option<&[&str]>,
        accepted_drift: &mut Vec<String>,
    ) {
        let (code, stdout) = observed;
        let selected = req.select(Some((*code).into()), stdout.as_bytes()).unwrap();
        let states = selected.states().unwrap();
        let mut audit = audit_for(&selected, stdout.as_bytes(), &states);
        let mut names: Vec<_> =
            written.unwrap_or_default().iter().map(ToString::to_string).collect();
        names.resize(3, "extra".into());
        for count in [None, Some(0), Some(1), Some(2), Some(3)] {
            audit.duties.steps = count.map(|n| Steps { position: 4, names: names[..n].to_vec() });
            let bytes = encode(&audit);
            let released = selected.release(&bytes, &audit.request, &states);
            let case = format!(
                "{} exit={code} refs={} written={written:?} offered={count:?}",
                audit.model,
                audit.duties.refinements.len()
            );
            if written.is_some_and(|w| w.len() == count.unwrap_or_default()) {
                assert_eq!(encode(&released.unwrap()), bytes, "{case}");
            } else if let Err(error) = released {
                assert_refusal(&audit.model, error, "deadline step count drift", &case);
            } else {
                accepted_drift.push(case);
            }
        }
    }

    #[test]
    fn release_counts_written_steps_for_both_answers() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("steps.spock");
        let file = path.to_str().unwrap();
        let one = "step_properties = [State::rises];";
        let two = "step_properties = [State::rises, State::bounded];";
        let mut accepted = Vec::new();
        for (case, parent, child, names) in [
            ("absent", "", "", &[][..]),
            ("empty", "step_properties = [];", "", &[]),
            ("one", "", one, &["rises"]),
            ("several", "", two, &["rises", "bounded"]),
            (
                "duplicate",
                "",
                "step_properties = [State::rises, State::rises];",
                &["rises", "rises"],
            ),
            ("inherited", two, "", &["rises", "bounded"]),
            ("overridden", two, one, &["rises"]),
        ] {
            for (base, exit) in [("deadline_ok", 0), (BAD, 1)] {
                let source = format!("{}model {case} {{ ..{base}; {child} }}", step_source(parent));
                std::fs::write(file, &source).unwrap();
                let req = request(file, &source, case);
                assert_eq!(req.program.model.step_properties.len(), names.len());
                let observed = req.observe(8 << 30).unwrap();
                assert_eq!(observed.0, exit, "{case} {observed:?}");
                check_listings(&req, &observed, Some(names), &mut accepted);
            }
        }
        assert!(accepted.is_empty(), "released step drift: {accepted:#?}");
    }

    #[test]
    fn release_excludes_generated_steps_and_refuses_underflow() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("mixed.spock");
        let file = path.to_str().unwrap();
        let mut accepted = Vec::new();
        let plain = step_source("step_properties = [State::rises];");
        for (model, exit) in [("deadline_ok", 0), (BAD, 1)] {
            for n in 1..=2 {
                let maps = vec!["high via State::frozen"; n].join(", ");
                let source = plain.replace(
                    "step_properties = [State::rises];",
                    &format!("step_properties = [State::rises]; refines = [{maps}];"),
                ) + "\nspec high { init = State::init; next = State::direct; }\n";
                std::fs::write(file, &source).unwrap();
                // The deadline origin reader excludes specs. Keep the same deadline
                // occurrence, but use real common lowering for this release-only case.
                assert!(matches!(
                    Request::read(file, &source, model, NonZeroUsize::MIN),
                    Err(Refusal::Unsupported(_))
                ));
                let ast = spock_syntax::parse(&source).unwrap();
                let loaded = spock_types::lower_with_expect(&ast, file, Some(model)).unwrap();
                let mut req = request(file, &plain, model);
                req.source = &source;
                req.parameters.sha256 = format!("{:x}", Sha256::digest(source.as_bytes()));
                req.program = loaded.program;
                assert_eq!(req.program.model.step_properties.len(), 1 + n);
                assert_eq!(req.program.model.refinements.len(), n);
                let observed = req.observe(8 << 30).unwrap();
                assert_eq!(observed.0, exit, "{observed:?}");
                check_listings(&req, &observed, Some(&["rises"]), &mut accepted);

                // Corrupt only the inventory after ordinary search: 0 < 1 and 1 < 2.
                req.program.model.step_properties.truncate(n - 1);
                check_listings(&req, &observed, None, &mut accepted);
            }
        }
        assert!(accepted.is_empty(), "released step drift: {accepted:#?}");
    }

    #[test]
    fn ordinary_command_selects_both_signs_on_both_sources() {
        for (file, model, name, expected) in [
            (DEADLINE, "deadline_ok", "State::quick", vec![]),
            (DEADLINE, BAD, "State::quick", vec![0, 1, 2]),
            (HANDSHAKE, "handshake_ok", "State::response", vec![]),
            (HANDSHAKE, "handshake_bad", "State::response", vec![0, 1, 2, 3]),
        ] {
            let source = std::fs::read_to_string(file).unwrap();
            let req = request(file, &source, model);
            assert_eq!(req.source(), source);
            let output = run(file, model, 100);
            let code = output.code;
            let selected = req.select(code, &output.stdout).unwrap();
            selected.confirm(&encode(&req), code, &output.stdout).unwrap();
            match selected.observation() {
                (0, Ordinary::Holds) => assert!(expected.is_empty()),
                (1, Ordinary::Refuted(miss)) => {
                    let (history, t, far) = miss.prefix();
                    let mut raw: Output = serde_json::from_slice(&output.stdout).unwrap();
                    assert!(
                        matches!(&raw.outcome, Outcome::Property { name: found, .. } if found == name)
                    );
                    let w = witness(&mut raw);
                    assert_eq!(w.property, PropertyOccurrence { position: 3, index: 0 });
                    assert_eq!(history, w.history);
                    assert_eq!((t, far), (0, expected.len() - 1));
                    let values: Vec<_> = history.iter().map(|s| s.fields[0].clone()).collect();
                    assert_eq!(values, expected.into_iter().map(Value::Int).collect::<Vec<_>>());
                }
                other => panic!("unexpected observation {other:?}"),
            }
        }
    }

    #[test]
    fn miss_requires_the_original_property_prefix_and_cut() {
        let source = std::fs::read_to_string(DEADLINE).unwrap();
        let req = request(DEADLINE, &source, BAD);
        let output = run(DEADLINE, BAD, 100);
        let code = output.code;
        let bytes = encode(&req);
        let selected = req.select(code, &output.stdout).unwrap();
        let refuses = |change: fn(&mut Witness), reason| {
            selected.confirm(&bytes, code, &output.stdout).unwrap();
            let mut raw: Output = serde_json::from_slice(&output.stdout).unwrap();
            change(witness(&mut raw));
            assert_eq!(selected.confirm(&bytes, code, &encode(&raw)), Err(reason));
        };
        refuses(|w| w.property.position += 1, Refusal::Occurrence);
        refuses(|w| w.property.index += 1, Refusal::Occurrence);
        refuses(|w| w.far = 0, Refusal::Length);
        refuses(|w| w.t = usize::MAX, Refusal::Length);
        refuses(
            |w| {
                w.history.pop();
            },
            Refusal::Length,
        );
        refuses(|w| w.history.push(w.history[0].clone()), Refusal::Length);
        refuses(
            |w| {
                w.t += 1;
                w.far -= 1;
            },
            Refusal::Cut,
        );
        refuses(|w| w.history.swap(1, 2), Refusal::History);
        refuses(|w| w.history[1].action = None, Refusal::History);
        refuses(|w| w.back_to = Some(0), Refusal::NotPrefix);

        // The graph search elides idle edges. Insert one stutter in the actual
        // detour prefix for the two valid cuts from FairDueSealControls.
        let mut repeated: Output = serde_json::from_slice(&output.stdout).unwrap();
        let w = witness(&mut repeated);
        w.history.insert(1, w.history[0].clone());
        w.far += 1;
        let original = encode(&repeated);
        let frozen = req.select(code, &original).unwrap();
        frozen.confirm(&bytes, code, &original).unwrap();
        let w = witness(&mut repeated);
        (w.t, w.far) = (1, 2);
        let swapped = encode(&repeated);
        req.select(code, &swapped).unwrap();
        assert_eq!(frozen.confirm(&bytes, code, &swapped), Err(Refusal::Cut));

        let states = frozen.states().unwrap();
        let mut audit = audit_for(&frozen, &original, &states);
        frozen.release(&encode(&audit), &audit.request, &states).unwrap();
        for (case, t, far) in [("other valid trigger", 1, 2), ("changed far", 0, 2)] {
            let miss = audit.miss.as_mut().unwrap();
            (miss.t, miss.far) = (t, far);
            let Err(error) = frozen.release(&encode(&audit), &audit.request, &states) else {
                panic!("accepted {case} on the frozen repeated history");
            };
            assert_refusal(BAD, error, "deadline prefix or cut drift", case);
        }
    }

    #[test]
    fn transported_request_cannot_replace_the_selection() {
        let source = std::fs::read_to_string(DEADLINE).unwrap();
        let req = request(DEADLINE, &source, BAD);
        let output = run(DEADLINE, BAD, 100);
        let code = output.code;
        let selected = req.select(code, &output.stdout).unwrap();
        let confirm = |bytes: &[u8]| selected.confirm(bytes, code, &output.stdout);
        confirm(&encode(&req)).unwrap();
        let changed = source.replace("within(1)", "within(2)");
        assert_eq!(confirm(&encode(&request(DEADLINE, &changed, BAD))), Err(Refusal::Digest));
        let other = Request::read(DEADLINE, &source, BAD, NonZeroUsize::new(99).unwrap()).unwrap();
        assert_eq!(confirm(&encode(&other)), Err(Refusal::Limits));
        for key in ["cap", "work"] {
            let mut drift = serde_json::to_value(&req).unwrap();
            drift[key] = 1.into();
            assert_eq!(confirm(&encode(&drift)), Err(Refusal::Limits));
        }
        let crossing = |change: fn(&mut Output), reason| {
            confirm(&encode(&req)).unwrap();
            let mut raw: Output = serde_json::from_slice(&output.stdout).unwrap();
            change(&mut raw);
            assert_eq!(selected.confirm(&encode(&req), code, &encode(&raw)), Err(reason));
        };
        crossing(|o| o.file = HANDSHAKE.into(), Refusal::File);
        crossing(|o| o.model = "handshake_bad".into(), Refusal::Model);
        crossing(
            |o| {
                let Outcome::Property { name, .. } = &mut o.outcome else { panic!() };
                *name = "State::response".into();
            },
            Refusal::OtherProperty,
        );
        assert_eq!(
            req.select(Some(0), &output.stdout).unwrap_err(),
            Refusal::WrongExit { expected: 1, actual: 0 }
        );
        assert_eq!(req.select(None, &output.stdout).unwrap_err(), Refusal::Killed);
    }

    #[test]
    fn strict_wire_includes_nullable_and_nested_fields() {
        let source = std::fs::read_to_string(DEADLINE).unwrap();
        let req = request(DEADLINE, &source, BAD);
        let output = run(DEADLINE, BAD, 100);
        let decode = |bytes: &[u8]| req.select(output.code, bytes);
        decode(&output.stdout).unwrap();
        let mut raw: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let state = &mut raw["outcome"]["witness"]["history"][0];
        state.as_object_mut().unwrap().remove("action").unwrap();
        assert_eq!(decode(&encode(&raw)).unwrap_err(), Refusal::Malformed);
        let mut raw: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        raw["outcome"]["witness"]["history"][0]["extra"] = 1.into();
        assert_eq!(decode(&encode(&raw)).unwrap_err(), Refusal::Malformed);
        let duplicate =
            String::from_utf8(output.stdout).unwrap().replace("\"t\":0", "\"t\":0,\"t\":0");
        assert_eq!(decode(duplicate.as_bytes()).unwrap_err(), Refusal::Malformed);
    }

    #[test]
    fn real_parking_can_have_zero_offset_and_a_cycle_keeps_repeats() {
        let source = std::fs::read_to_string(DEADLINE).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("variant.spock");
        let file = path.to_str().unwrap();
        for (step, expected) in [("self.n", vec![0]), ("1 - self.n", vec![0, 1, 0])] {
            let text = source.replace("if self.n == 0 { 1 } else { 2 }", step);
            std::fs::write(file, &text).unwrap();
            let req = request(file, &text, BAD);
            let out = run(file, BAD, 100);
            let selected = req.select(out.code, &out.stdout).unwrap();
            let (1, Ordinary::Refuted(miss)) = selected.observation() else { panic!() };
            let (history, t, far) = miss.prefix();
            assert_eq!((t, far), (0, expected.len() - 1));
            let values: Vec<_> = history.iter().map(|s| s.fields[0].clone()).collect();
            assert_eq!(values, expected.into_iter().map(Value::Int).collect::<Vec<_>>());
        }
    }

    #[test]
    fn stops_and_wrong_success_exit_have_no_selection() {
        let source = std::fs::read_to_string(DEADLINE).unwrap();
        let req = request(DEADLINE, &source, "deadline_ok");
        let ok = run(DEADLINE, "deadline_ok", 100);
        req.select(ok.code, &ok.stdout).unwrap();
        assert_eq!(
            req.select(Some(1), &ok.stdout).unwrap_err(),
            Refusal::WrongExit { expected: 0, actual: 1 }
        );
        let limited = run(DEADLINE, "deadline_ok", 1);
        let small = Request::read(DEADLINE, &source, "deadline_ok", NonZeroUsize::MIN).unwrap();
        assert!(matches!(small.select(limited.code, &limited.stdout), Err(Refusal::Exhausted(_))));
        assert!(matches!(
            Request::read(DEADLINE, &source, "missing", NonZeroUsize::MIN),
            Err(Refusal::Unsupported(_))
        ));
        let mut raw: Output = serde_json::from_slice(&ok.stdout).unwrap();
        for (outcome, reason) in [
            (Outcome::Unverified, Refusal::Unverified),
            (
                Outcome::Unsupported { message: "syntax".into() },
                Refusal::Unsupported("syntax".into()),
            ),
            (Outcome::Invalid { message: "invalid".into() }, Refusal::Invalid("invalid".into())),
            (Outcome::Fault { message: "undefined".into() }, Refusal::Fault("undefined".into())),
        ] {
            raw.outcome = outcome;
            assert_eq!(req.select(Some(150), &encode(&raw)).unwrap_err(), reason);
        }
    }
}
