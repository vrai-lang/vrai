//! Experimental fair past is a separate, all-or-nothing source claim.
//! Keep it out of the fallback, projection and expectation-grade routes.
use crate::CheckArgs;
use crate::source_certificate::{Place, Steps, profile, run_limits::Limits};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::{Value, json};
use std::io::Write;
use std::process::ExitCode;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    statement: String,
    request: String,
    model: String,
    status: String,
    duties: Duties,
    #[serde(default, deserialize_with = "present")]
    prefix: Option<Vec<Value>>,
    #[serde(default, deserialize_with = "present")]
    at: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    lasso: Option<WireLasso>,
}

// A failure key may be absent, but an explicit null cannot stand for absence.
fn present<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(decoder).map(Some)
}

// The closing edge and the step listing are nullable but mandatory. Using
// deserialize_with prevents serde from defaulting a missing Option to None.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireLasso {
    states: Vec<Value>,
    #[serde(deserialize_with = "Option::deserialize")]
    back: Option<usize>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Duties {
    name: String,
    property: Place,
    written: Vec<Place>,
    instances: Vec<Instance>,
    invariants: Vec<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    steps: Option<Steps>,
    refinements: Vec<Place>,
}

#[derive(Deserialize, Serialize)]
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

fn refuse(model: Option<&str>, reason: String) -> u8 {
    let record = json!({
        "experimental": true, "unsigned": true, "profile": profile(), "model": model,
        "result": {"status": "unverified", "reason": reason}
    });
    // The watcher holds the run lock. A closed pipe must not unwind past its exit.
    let _ = writeln!(std::io::stdout().lock(), "{record}");
    crate::SPEC_ERROR
}

pub(super) fn run(args: &CheckArgs, limits: Limits) -> ExitCode {
    match validator::validate(args, limits) {
        Ok(verdict) => verdict.write(),
        Err(why) => ExitCode::from(refuse(args.suite.model.as_deref(), why.to_string())),
    }
}

mod validator {
    use crate::CheckArgs;
    use crate::source_certificate::fair_past::{Duties, Receipt, refuse};
    use crate::source_certificate::{
        FRONTEND, FiniteBudget, LIMIT, Lasso, check_options, grade, graph, load, profile,
        run_limits::{Limits, Run},
    };
    use anyhow::{Context, ensure};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use spock_engine::{Ending, Options, Outcome};
    use spock_types::{Entry, SourceRoot};
    use std::io::Write;
    use std::process::{Command, ExitCode, Stdio};

    enum Answer {
        Holds,
        Refuted { prefix: Vec<Value>, at: usize, lasso: Lasso },
    }

    struct Evidence {
        model: String,
        request: String,
        duties: Duties,
        ordinary: Value,
        answer: Answer,
    }

    /// Typed Rust checks bound this ordinary observation to the checker's
    /// byte-identical audited.json, and Run::finish succeeded. One consuming
    /// writer derives both JSON and exit. The claim remains experimental and
    /// unsigned. Independent Lean replay (#2050) and detecting new writers or
    /// changed dispatch (#2051 structural audit) are separate checks. Finish
    /// does not check CAUGHT signals or memory spikes between watcher ticks.
    #[must_use]
    pub(super) struct VerifiedVerdict {
        evidence: Evidence,
    }

    pub(super) fn validate(args: &CheckArgs, limits: Limits) -> anyhow::Result<VerifiedVerdict> {
        let selected = args.suite.model.clone();
        let run = Run::begin(limits, move |why| i32::from(refuse(selected.as_deref(), why)))?;
        let evidence = check(args, &run);
        // Even on a check error, clean up and give a late limit precedence.
        run.finish().map_err(anyhow::Error::msg)?;
        Ok(VerifiedVerdict { evidence: evidence? })
    }

    fn check(args: &CheckArgs, run: &Run) -> anyhow::Result<Evidence> {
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
        let refuted = match &report.outcome {
            Outcome::Ok => false,
            Outcome::TemporalViolated { ending: Ending::Prefix, name: found, trace }
                if found == name && !trace.is_empty() =>
            {
                true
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
            audited.is_file() && !audited.is_symlink() && std::fs::read(audited)? == output.stdout,
            "missing or changed fair past audit: {}",
            String::from_utf8_lossy(&output.stdout)
        );
        let receipt: Receipt = serde_json::from_slice(&output.stdout)?;
        let d = &receipt.duties;
        ensure!(
            receipt.statement == "FairPastStatementV11.Claim"
                && receipt.request == format!("{:x}", Sha256::digest(&request))
                && receipt.model == model
                && receipt.status == if refuted { "refuted" } else { "verified-full" }
                && &d.name == name
                && d.property.index == 0
                && d.covers_fairness(&program.model.fairness)
                && d.refinements.len() == read.requests.len()
                && d.invariants.len() == program.model.invariants.len()
                && d.steps.as_ref().map_or(0, |s| s.names.len()) == read.listed().len(),
            "fair past request drift"
        );
        let answer = match (refuted, receipt.prefix, receipt.at, receipt.lasso) {
            (false, None, None, None) => Answer::Holds,
            (true, Some(prefix), Some(n), Some(wire)) => {
                let lasso = Lasso { states: wire.states, back: wire.back };
                let trace = engine["trace"].as_array().context("missing ordinary trace")?;
                ensure!(
                    !prefix.is_empty()
                        && n == prefix.len() - 1
                        && prefix.iter().eq(trace.iter().map(|step| &step["state"]))
                        && lasso.states.starts_with(&prefix)
                        && lasso.closes(),
                    "fair past prefix drift"
                );
                Answer::Refuted { prefix, at: n, lasso }
            }
            _ => anyhow::bail!("fair past outcome drift"),
        };
        Ok(Evidence {
            model: receipt.model,
            request: receipt.request,
            duties: receipt.duties,
            ordinary: engine,
            answer,
        })
    }

    impl VerifiedVerdict {
        pub(super) fn write(self) -> ExitCode {
            let Evidence { model, request, duties, ordinary, answer } = self.evidence;
            let (status, exit) = match answer {
                Answer::Holds => ("verified-full", ExitCode::SUCCESS),
                Answer::Refuted { .. } => ("refuted", ExitCode::FAILURE),
            };
            let mut receipt = json!({
                "statement": "FairPastStatementV11.Claim", "request": request,
                "model": model, "status": status, "duties": duties
            });
            if let Answer::Refuted { prefix, at, lasso } = answer {
                receipt["prefix"] = json!(prefix);
                receipt["at"] = json!(at);
                receipt["lasso"] = json!(lasso);
            }
            let record = json!({
                "experimental": true, "unsigned": true, "profile": profile(), "model": model,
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
    use super::*;
    use crate::source_certificate::Lasso;

    fn duties(steps: Option<Steps>) -> Duties {
        let clause = Place { position: 2, index: 0 };
        Duties {
            name: "State::ordered".into(),
            property: Place { position: 3, index: 0 },
            written: vec![clause],
            instances: vec![Instance {
                clause,
                strong: true,
                names: vec!["target".into()],
                values: vec![json!(2)],
            }],
            invariants: vec![1],
            steps,
            refinements: vec![Place { position: 4, index: 0 }],
        }
    }

    #[test]
    fn nullable_duties_and_loop_edges_require_a_key_and_keep_their_value() {
        for steps in [None, Some(Steps { position: 5, names: vec!["State::moves".into()] })] {
            let mut wire = json!(duties(steps));
            let decoded: Duties = serde_json::from_value(wire.clone()).unwrap();
            assert_eq!(json!(decoded), wire);
            wire.as_object_mut().unwrap().remove("steps").unwrap();
            assert!(serde_json::from_value::<Duties>(wire).is_err());
        }
        for back in [None, Some(0)] {
            let mut wire = json!(Lasso { states: vec![json!({"n": 0}), json!({"n": 1})], back });
            let decoded: WireLasso = serde_json::from_value(wire.clone()).unwrap();
            assert_eq!(json!(Lasso { states: decoded.states, back: decoded.back }), wire);
            wire.as_object_mut().unwrap().remove("back").unwrap();
            assert!(serde_json::from_value::<WireLasso>(wire).is_err());
        }
    }

    #[test]
    fn omitted_failure_fields_are_distinct_from_explicit_nulls() {
        let wire = json!({
            "statement": "FairPastStatementV11.Claim", "model": "example",
            "status": "verified-full", "request": "0".repeat(64), "duties": duties(None)
        });
        let holds: Receipt = serde_json::from_value(wire.clone()).unwrap();
        assert!(holds.prefix.is_none() && holds.at.is_none() && holds.lasso.is_none());
        for key in ["prefix", "at", "lasso"] {
            let mut changed = wire.clone();
            changed[key] = Value::Null;
            assert!(serde_json::from_value::<Receipt>(changed).is_err(), "accepted null {key}");
        }
    }
}
