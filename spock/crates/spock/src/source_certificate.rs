//! Checkout-local experiment. No use of the suite cache or expectation grader.
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, parser::ValueSource};
use serde::{Deserialize, Serialize};
use serde_json::json;
use spock_types::{Disk, SourceRoot};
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
    VerifiedFull { engine: Engine },
    VerifiedProjected { engine: Engine, scope: Scope },
    Refuted { engine: Engine, scope: Scope, failure: serde_json::Value, states: usize },
    Unverified { reason: String, scope: Option<Scope> },
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    omitted: Vec<(String, usize)>,
    pending: Vec<(usize, Vec<String>, Vec<String>)>,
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
    let source = std::fs::read_to_string(path)?;
    let ast = spock_syntax::parse(&source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let root = SourceRoot::infer_on_disk(entry)?;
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
    let request = json!({"graph":graph,"model":model,"consent":args.experimental_allow_projection,
        "limit":args.experimental_source_limit.unwrap_or(512)});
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
    match &result {
        Disposition::VerifiedProjected { scope, .. } => {
            anyhow::ensure!(
                args.experimental_allow_projection && !scope.omitted.is_empty(),
                "projection drift"
            );
        }
        Disposition::Refuted { scope, failure, states, .. } => {
            anyhow::ensure!(
                args.experimental_allow_projection
                    || (scope.omitted.is_empty() && scope.pending.is_empty()),
                "projection drift"
            );
            anyhow::ensure!(!failure.is_null() && *states > 0, "empty counterexample");
        }
        _ => {}
    }
    Ok(result)
}

pub(super) fn run(args: &CheckArgs) -> ExitCode {
    let result = check(args)
        .unwrap_or_else(|err| Disposition::Unverified { reason: err.to_string(), scope: None });
    let code = match result {
        Disposition::VerifiedFull { .. } | Disposition::VerifiedProjected { .. } => 0,
        Disposition::Refuted { .. } => 1,
        Disposition::Unverified { .. } => 15,
    };
    println!(
        "{}",
        json!({"experimental":true,"unsigned":true,"model":args.suite.model,"result":result})
    );
    ExitCode::from(code)
}
