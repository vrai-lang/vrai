//! Checkout-local experiment. No use of the suite cache or expectation grader.
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, parser::ValueSource};
use serde::{Deserialize, Serialize};
use serde_json::json;
use spock_engine::{ErrorKind, Options, Outcome};
use spock_types::{Constants, Disk, Entry, SourceRoot};
use std::io::Write;
use std::process::{Command, ExitCode, Stdio};

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
enum Engine {
    Induction,
    Finite,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case", deny_unknown_fields)]
enum Disposition {
    VerifiedFull {
        engine: Engine,
        semantics: Semantics,
    },
    /// Nothing is omitted, but the claim holds only within the listed state constraints.
    VerifiedFullConstrained {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
    },
    VerifiedProjected {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
    },
    Refuted {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        failure: serde_json::Value,
        states: usize,
    },
    Unverified {
        reason: String,
        scope: Option<Scope>,
    },
}

/// The Lean definitions that the theorem is stated in.
#[derive(Deserialize, Serialize)]
enum Semantics {
    #[serde(rename = "v1.1")]
    Current,
    /// Symbolic rules only. They have no v1.1 counterpart yet.
    #[serde(rename = "v1.0.1")]
    Frozen,
}

/// The distinct states that the engine may visit while it looks for a counterexample.
const HUNT: u64 = 1 << 17;

/// What the engine says about state safety. It never decides a verdict, but it can withhold one.
enum Answer {
    Safe,
    /// The states of a counterexample, as `spock check --json` writes them.
    Unsafe(serde_json::Value),
    /// The budget ran out, or something else ended the search.
    Unknown,
}

/// Asks the engine for a counterexample to state safety. Everything else that the model asks for
/// is dropped, so a failed property can't hide a failed invariant.
fn hunt(program: &spock_ir::Program) -> Answer {
    let mut program = program.clone();
    program.model.properties.clear();
    program.model.step_properties.clear();
    program.model.fairness.clear();
    let options =
        Options { workers: 4, progress: false, max_distinct: Some(HUNT), ..Options::default() };
    let outcome = spock_engine::check(&program, &options).outcome;
    match &outcome {
        Outcome::Ok => Answer::Safe,
        Outcome::InvariantViolated { trace, .. }
        | Outcome::Deadlock { trace }
        | Outcome::Error { trace, kind: ErrorKind::Undefined, .. } => {
            Answer::Unsafe(spock_report::json::trace_json(&program, trace))
        }
        _ => Answer::Unknown,
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    omitted: Vec<(String, usize)>,
    constraints: Vec<(String, usize)>,
    pending: Vec<(usize, Vec<String>, Vec<String>)>,
}

/// Loads the model as `spock check` does and gives what it says when it won't check it. Lean
/// accepts some programs that the engine refuses, and those must not get a verdict.
fn admit(entry: Entry<'_>, model: &str) -> anyhow::Result<spock_ir::Program> {
    let loaded = spock_types::load_entry(entry, Some(model), Constants::Bound).map_err(|all| {
        let why = all.first().map_or("the model didn't load", |d| d.message.as_str());
        anyhow::anyhow!("engine refused: {why}")
    })?;
    if let Some(why) = crate::suite::run::view_refusal(&loaded.program) {
        anyhow::bail!("engine refused: {why}");
    }
    // One state is enough to compile the model and to find what the engine doesn't support.
    // Any answer about the model itself is ignored here.
    let options =
        Options { workers: 1, progress: false, max_distinct: Some(1), ..Options::default() };
    if let Outcome::Error { message, kind, .. } =
        spock_engine::check(&loaded.program, &options).outcome
        && matches!(kind, ErrorKind::Internal | ErrorKind::Limit | ErrorKind::EmptyInit)
    {
        anyhow::bail!("engine refused: {message}");
    }
    Ok(loaded.program)
}

fn check(args: &CheckArgs) -> anyhow::Result<Disposition> {
    // Reject any other explicitly requested behavior, including future CLI options.
    let mut schema = Cli::command();
    let parsed = schema.try_get_matches_from_mut(std::env::args_os())?;
    let command = parsed.subcommand_matches("check").unwrap_or(&parsed);
    let options =
        schema.find_subcommand("check").ok_or_else(|| anyhow::anyhow!("missing check command"))?;
    for arg in options.get_arguments() {
        let id = arg.get_id();
        if command.value_source(id.as_str()) == Some(ValueSource::CommandLine)
            && !matches!(
                id.as_str(),
                "paths"
                    | "model"
                    | "experimental_source_certificate"
                    | "experimental_allow_projection"
                    | "experimental_source_limit"
                    | "experimental_source_hint"
            )
        {
            anyhow::bail!("incompatible option {id}");
        }
    }
    let [path] = args.suite.paths.as_slice() else {
        anyhow::bail!("one source file required");
    };
    let Some(model) = &args.suite.model else { anyhow::bail!("--model required") };
    let Some(entry) = path.to_str() else { anyhow::bail!("expected UTF-8 path") };
    let hint = match &args.experimental_source_hint {
        Some(file) => serde_json::from_slice(&std::fs::read(file)?)
            .map_err(|e| anyhow::anyhow!("hint rejected: {e}"))?,
        None => serde_json::Value::Null,
    };
    anyhow::ensure!(
        args.experimental_source_hint.is_none() || hint.is_object(),
        "hint rejected: not an object"
    );
    let source = std::fs::read_to_string(path)?;
    let root = SourceRoot::infer_on_disk(entry)?;
    let program = admit(Entry { path: entry, source: &source, root: &root, files: &Disk }, model)?;
    let ast = spock_syntax::parse(&source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let used = spock_types::used_files(&ast, entry, &root, &Disk)
        .map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let mut files = vec![json!({"path":entry,"module":root.module_of(entry),"ast":ast})];
    for (path, imported) in used {
        files.push(json!({"path":path,"module":root.module_of(&path),"ast":imported}));
    }
    let models = spock_types::models(&ast);
    anyhow::ensure!(models.contains(model), "unknown model");
    // No translation results are supplied to the source reader.
    let graph =
        json!({"entry":entry,"root":root.dir_path(),"files":files,"models":models,"lowered":{}});
    let answer = hunt(&program);
    let found = match &answer {
        Answer::Unsafe(trace) => json!({"trace":trace}),
        Answer::Safe | Answer::Unknown => serde_json::Value::Null,
    };
    let request = json!({"graph":graph,"model":model,"consent":args.experimental_allow_projection,
        "limit":args.experimental_source_limit.unwrap_or(4200),"hint":hint,"engine":found});
    let mut child = Command::new("python3")
        .args([
            "-I",
            "-B",
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../formal/experimental/f0/frontend/cli/check.py"
            ),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = child.stdin.take().ok_or_else(|| anyhow::anyhow!("checker input"))?;
    let sent = input.write_all(&serde_json::to_vec(&request)?);
    drop(input);
    let output = child.wait_with_output()?;
    sent?;
    anyhow::ensure!(output.status.success(), "checker failed");
    let result: Disposition = serde_json::from_slice(&output.stdout)?;
    // The engine's own reading of the model says whether it is constrained.
    let constrained =
        !program.model.constraints.is_empty() || !program.model.step_constraints.is_empty();
    match &result {
        Disposition::VerifiedFull { .. } => {
            anyhow::ensure!(!constrained, "constraint drift");
        }
        Disposition::VerifiedFullConstrained { scope, .. } => {
            anyhow::ensure!(
                scope.omitted.is_empty() && scope.pending.is_empty(),
                "projection drift"
            );
            anyhow::ensure!(constrained && !scope.constraints.is_empty(), "constraint drift");
        }
        Disposition::VerifiedProjected { scope, .. } => {
            anyhow::ensure!(constrained != scope.constraints.is_empty(), "constraint drift");
            anyhow::ensure!(
                args.experimental_allow_projection && !scope.omitted.is_empty(),
                "projection drift"
            );
        }
        Disposition::Refuted { scope, failure, states, .. } => {
            anyhow::ensure!(constrained != scope.constraints.is_empty(), "constraint drift");
            anyhow::ensure!(
                args.experimental_allow_projection
                    || (scope.omitted.is_empty() && scope.pending.is_empty()),
                "projection drift"
            );
            anyhow::ensure!(!failure.is_null() && *states > 0, "empty counterexample");
        }
        Disposition::Unverified { .. } => {}
    }
    if let Some(why) = contradiction(&result, &answer) {
        anyhow::bail!("engine disagrees: {why}");
    }
    Ok(result)
}

/// Two readings of one model that contradict each other support no verdict.
fn contradiction(result: &Disposition, answer: &Answer) -> Option<&'static str> {
    match (result, answer) {
        (Disposition::Unverified { .. }, _) | (_, Answer::Unknown) => None,
        (Disposition::Refuted { .. }, Answer::Safe) => Some("it found no violation"),
        (Disposition::Refuted { .. }, Answer::Unsafe(_)) => None,
        (_, Answer::Unsafe(_)) => Some("it found a violation"),
        (_, Answer::Safe) => None,
    }
}

pub(super) fn run(args: &CheckArgs) -> ExitCode {
    let result = check(args)
        .unwrap_or_else(|err| Disposition::Unverified { reason: err.to_string(), scope: None });
    let code = match result {
        Disposition::VerifiedFull { .. }
        | Disposition::VerifiedFullConstrained { .. }
        | Disposition::VerifiedProjected { .. } => 0,
        Disposition::Refuted { .. } => 1,
        Disposition::Unverified { .. } => 15,
    };
    println!(
        "{}",
        json!({"experimental":true,"unsigned":true,"model":args.suite.model,"result":result})
    );
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scope() -> Scope {
        Scope { omitted: vec![], constraints: vec![], pending: vec![] }
    }

    #[test]
    fn a_verdict_never_contradicts_the_engine() {
        let (engine, semantics) = (|| Engine::Finite, || Semantics::Current);
        let safe = [
            Disposition::VerifiedFull { engine: engine(), semantics: semantics() },
            Disposition::VerifiedFullConstrained {
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
            },
            Disposition::VerifiedProjected {
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
            },
        ];
        let refuted = Disposition::Refuted {
            engine: engine(),
            semantics: semantics(),
            scope: scope(),
            failure: json!("deadlock"),
            states: 1,
        };
        let unverified = Disposition::Unverified { reason: "limit".into(), scope: None };
        let unsafe_ = Answer::Unsafe(json!([]));
        for result in &safe {
            assert!(contradiction(result, &unsafe_).is_some());
            assert!(contradiction(result, &Answer::Safe).is_none());
            assert!(contradiction(result, &Answer::Unknown).is_none());
        }
        assert!(contradiction(&refuted, &Answer::Safe).is_some());
        assert!(contradiction(&refuted, &unsafe_).is_none());
        assert!(contradiction(&refuted, &Answer::Unknown).is_none());
        for answer in [Answer::Safe, unsafe_, Answer::Unknown] {
            assert!(contradiction(&unverified, &answer).is_none());
        }
    }
}
