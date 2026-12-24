//! Checkout-local experiment. No use of the suite cache or expectation grader.
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, parser::ValueSource};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest as _, Sha256};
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

/// The setting `step_properties` as the source has it: its position in the model, and the functions that
/// it lists.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Steps {
    position: usize,
    names: Vec<String>,
}

/// `step_properties` is there if the claim covers them. Then the scope does not list them as omitted.
#[derive(Deserialize, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case", deny_unknown_fields)]
enum Disposition {
    VerifiedFull {
        engine: Engine,
        semantics: Semantics,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
    },
    /// Nothing is omitted, but the claim holds only within the listed state constraints.
    VerifiedFullConstrained {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
    },
    VerifiedProjected {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
    },
    Refuted {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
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
}

/// The distinct states that the engine may visit while it looks for a counterexample.
const HUNT: u64 = 1 << 17;
/// The most states that Lean may be asked to replay. The user can lower it but not raise it. Larger
/// models need a proof that does not list their states.
const LIMIT: u32 = 2_000;

/// The limit in force when the user asks for `asked`.
fn closure_limit(asked: Option<u32>) -> u32 {
    asked.map_or(LIMIT, |asked| asked.min(LIMIT))
}

/// What the engine says about the states and the step properties. It never decides a verdict, but it
/// can withhold one.
enum Answer {
    Safe,
    /// The states of a counterexample, as `spock check --json` writes them. If a step property is
    /// false the last one is the target of the step. If it faults the last one is the source.
    Unsafe(serde_json::Value),
    /// Safe, with every state that the search kept ([`spock_engine::StateSet`]). Under constraints
    /// those are the states that they admit.
    Closed(serde_json::Value),
    /// More states than a replay may hold. Safe as far as the search went, or in full.
    Large {
        safe: bool,
    },
    /// The budget ran out, or something else ended the search.
    Unknown,
}

/// The step properties that the source lists. The front end adds one for every refinement, with the
/// refinement's name. Lean has those as open requests, so they are none of the properties here.
fn listed(program: &spock_ir::Program) -> Vec<spock_ir::FnId> {
    let model = &program.model;
    let refines = |f: &spock_ir::FnId| {
        model.refinements.iter().any(|r| r.name == program.fns[f.index()].name)
    };
    model.step_properties.iter().copied().filter(|f| !refines(f)).collect()
}

/// Asks the engine for a counterexample to the invariants or the listed step properties, and for the
/// states it kept if there is none. Everything else that the model asks for is dropped, so it can't
/// hide a failure that a claim is about. One search answers both, unless a reduction is needed to
/// finish it.
fn hunt(program: &spock_ir::Program, limit: usize) -> Answer {
    let limit = limit.min(LIMIT as usize);
    let mut program = program.clone();
    program.model.properties.clear();
    program.model.step_properties = listed(&program);
    program.model.fairness.clear();
    program.model.refinements.clear();
    let options =
        Options { workers: 4, progress: false, max_distinct: Some(HUNT), ..Options::default() };
    // Lean replays every state, so the engine may not skip those that a symmetry or a view
    // makes equal.
    let mut whole = program.clone();
    whole.model.symmetry.clear();
    whole.model.view = None;
    let (report, states) = spock_engine::check_states(&whole, &options, limit);
    match verdict(&whole, &report.outcome) {
        Answer::Safe => match states.map(serde_json::to_value) {
            Some(Ok(set)) => Answer::Closed(set),
            None if report.distinct > limit as u64 => Answer::Large { safe: true },
            // A state that the encoding has no form for.
            _ => Answer::Safe,
        },
        Answer::Unknown => {
            let large = matches!(report.outcome, Outcome::Error { kind: ErrorKind::Budget, .. });
            if large && whole.model == program.model {
                return Answer::Large { safe: false };
            }
            // A symmetry or a view may finish the search. So may the ordinary check, which
            // flattens fields, where this one stopped for another reason.
            match verdict(&program, &spock_engine::check(&program, &options).outcome) {
                Answer::Safe if large => Answer::Large { safe: true },
                Answer::Unknown if large => Answer::Large { safe: false },
                other => other,
            }
        }
        other => other,
    }
}

/// What an outcome says about the states and the listed step properties. A failed refinement has the
/// outcome of a step property too, but a name that the source doesn't list, and says nothing here.
fn verdict(program: &spock_ir::Program, outcome: &Outcome) -> Answer {
    match outcome {
        Outcome::Ok => Answer::Safe,
        Outcome::InvariantViolated { trace, .. }
        | Outcome::Deadlock { trace }
        | Outcome::Error { trace, kind: ErrorKind::Undefined, .. } => {
            Answer::Unsafe(spock_report::json::trace_json(program, trace))
        }
        Outcome::PropertyViolated { name, trace }
            if listed(program).iter().any(|f| program.fns[f.index()].name == *name) =>
        {
            Answer::Unsafe(spock_report::json::trace_json(program, trace))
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

/// The source reader and the registry of symbolic hints, in this checkout.
const FRONTEND: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/experimental/f0/frontend");

/// What the registry has for this very source and model: nothing, or the text and the model of a
/// hint. Without a text the model's own invariants are the hint. It chooses which proof Lean
/// attempts, never what the model means.
struct Registered {
    source: String,
    hint: Option<(String, String)>,
}

/// The model of a hint in `v11_sym/templates`. The file itself has only predicates.
const TEMPLATE: &str = "template";

/// A template with the model that asks its predicates of `model`, as `v11_sym/prove.py` writes it. The
/// first line of the file names them.
fn instance(text: &str, model: &str) -> anyhow::Result<String> {
    let invariants = text
        .lines()
        .next()
        .and_then(|line| line.strip_prefix("// invariants: "))
        .ok_or_else(|| anyhow::anyhow!("symbolic hint: the template names no invariants"))?;
    Ok(format!(
        "{text}\nmodel {TEMPLATE} {{\n    ..{model};\n    invariants = [{invariants}];\n}}\n"
    ))
}

fn registered(source: &str, model: &str) -> anyhow::Result<Option<Registered>> {
    let digest = format!("{:x}", Sha256::digest(source));
    let table = std::fs::read_to_string(format!("{FRONTEND}/cli/symbolic.tsv"))?;
    for row in table.lines().skip(1) {
        let row: Vec<&str> = row.split('\t').collect();
        let [of, _, _, name, hint, _, _] = row[..] else { anyhow::bail!("symbolic registry") };
        if (of, name) == (digest.as_str(), model) {
            let hint = match hint.split_once("::") {
                Some((file, name)) => {
                    let text = std::fs::read_to_string(format!("{FRONTEND}/v11_sym/{file}"))?;
                    let text = if name == TEMPLATE { instance(&text, model)? } else { text };
                    Some((text, name.to_owned()))
                }
                None => None,
            };
            return Ok(Some(Registered { source: digest, hint }));
        }
    }
    Ok(None)
}

/// Loads the model as `spock check` does and gives what it says when it won't check it. Lean
/// accepts some programs that the engine refuses, and those must not get a verdict.
fn load(entry: Entry<'_>, model: &str) -> anyhow::Result<spock_ir::Program> {
    let loaded = spock_types::load_entry(entry, Some(model), Constants::Bound).map_err(|all| {
        let why = all.first().map_or("the model didn't load", |d| d.message.as_str());
        anyhow::anyhow!("engine refused: {why}")
    })?;
    if let Some(why) = crate::suite::run::view_refusal(&loaded.program) {
        anyhow::bail!("engine refused: {why}");
    }
    Ok(loaded.program)
}

/// Compiles the model and finds what the engine doesn't support. One state is enough for that,
/// but `init` runs in full. A model that will not be searched is only compiled, so its starts may
/// be too many to list. Any answer about the model itself is ignored here.
fn admit(program: &spock_ir::Program, search: bool) -> anyhow::Result<()> {
    let options =
        Options { workers: 1, progress: false, max_distinct: Some(1), ..Options::default() };
    let outcome = match search {
        true => spock_engine::check(program, &options).outcome,
        false => spock_engine::compiles(program, &options),
    };
    if let Outcome::Error { message, kind, .. } = outcome
        && matches!(kind, ErrorKind::Internal | ErrorKind::Limit | ErrorKind::EmptyInit)
    {
        anyhow::bail!("engine refused: {message}");
    }
    Ok(())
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
    let program = load(Entry { path: entry, source: &source, root: &root, files: &Disk }, model)?;
    // A supplied hint comes first. No symbolic rule covers a step constraint.
    let symbolic = match hint.is_null() && program.model.step_constraints.is_empty() {
        true => registered(&source, model)?,
        false => None,
    };
    admit(&program, symbolic.is_none())?;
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
    let symbolic = symbolic
        .map(|found| -> anyhow::Result<_> {
            let hinted = match found.hint {
                None => serde_json::Value::Null,
                // The hint is a model that is added to the source. The claim is about `graph` alone.
                Some((text, name)) => {
                    let ast = spock_syntax::parse(&format!("{source}\n{text}"))
                        .map_err(|e| anyhow::anyhow!("symbolic hint: {}", e.message))?;
                    let models = spock_types::models(&ast);
                    anyhow::ensure!(models.contains(&name), "symbolic hint: unknown model");
                    let mut hinted = graph.clone();
                    hinted["files"][0]["ast"] = serde_json::to_value(ast)?;
                    hinted["models"] = json!(models);
                    hinted
                }
            };
            Ok(json!({"source":found.source,"graph":hinted}))
        })
        .transpose()?;
    let limit = closure_limit(args.experimental_source_limit);
    // A symbolic proof is for a model that is too large to search. The engine then has no answer,
    // which agrees with everything and proves nothing.
    let answer = match symbolic {
        Some(_) => Answer::Unknown,
        None => hunt(&program, limit as usize),
    };
    let found = match &answer {
        Answer::Unsafe(trace) => json!({"trace":trace}),
        Answer::Closed(set) => json!({"certificate":set}),
        Answer::Large { .. } => json!({"large":true}),
        Answer::Safe | Answer::Unknown => serde_json::Value::Null,
    };
    let request = json!({"graph":graph,"model":model,"consent":args.experimental_allow_projection,
        "limit":limit,"hint":hint,"engine":found,"symbolic":symbolic});
    let mut child = Command::new("python3")
        .args(["-I", "-B", &format!("{FRONTEND}/cli/check.py")])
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
    let expected = listed(&program);
    let expected: Vec<&str> =
        expected.iter().map(|f| program.fns[f.index()].name.as_str()).collect();
    anyhow::ensure!(accounted(&result, &expected), "step property drift");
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

/// Whether a conclusion names the step properties that the engine reads, or lists them as omitted. Lean
/// names a function without its type. An empty setting is one that the engine does not see.
fn accounted(result: &Disposition, expected: &[&str]) -> bool {
    let (covered, scope) = match result {
        Disposition::VerifiedFull { step_properties, .. } => (step_properties, None),
        Disposition::VerifiedFullConstrained { step_properties, scope, .. }
        | Disposition::VerifiedProjected { step_properties, scope, .. }
        | Disposition::Refuted { step_properties, scope, .. } => (step_properties, Some(scope)),
        Disposition::Unverified { .. } => return true,
    };
    let omitted =
        scope.is_some_and(|scope| scope.omitted.iter().any(|(name, _)| name == "step_properties"));
    // A step can only fail in a listed place of a covered setting.
    let failing = match result {
        Disposition::Refuted { failure, .. } => {
            failure.get("stepPropertyFalse").or_else(|| failure.get("stepPropertyFault"))
        }
        _ => None,
    };
    let placed = failing.is_none_or(|step| {
        let slot = step["slot"].as_u64().and_then(|slot| usize::try_from(slot).ok());
        covered.as_ref().zip(slot).is_some_and(|(steps, slot)| slot < steps.names.len())
    });
    if !placed {
        return false;
    }
    match covered {
        Some(steps) => {
            !omitted
                && steps.names.len() == expected.len()
                && steps
                    .names
                    .iter()
                    .zip(expected)
                    .all(|(name, full)| full.rsplit("::").next() == name.rsplit("::").next())
        }
        None => omitted || expected.is_empty(),
    }
}

/// Two readings of one model that contradict each other support no verdict. That includes a claim that
/// leaves the step properties out when the engine finds a step that breaks one.
fn contradiction(result: &Disposition, answer: &Answer) -> Option<&'static str> {
    match (result, answer) {
        (Disposition::Unverified { .. }, _)
        | (_, Answer::Unknown | Answer::Large { safe: false }) => None,
        (
            Disposition::Refuted { .. },
            Answer::Safe | Answer::Closed(_) | Answer::Large { safe: true },
        ) => Some("it found no violation"),
        (Disposition::Refuted { .. }, Answer::Unsafe(_)) => None,
        (_, Answer::Unsafe(_)) => Some("it found a violation"),
        (_, Answer::Safe | Answer::Closed(_) | Answer::Large { safe: true }) => None,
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

    fn program(source: &str, model: &str) -> spock_ir::Program {
        at(&format!("spock/specs/{source}"), model)
    }

    /// A model of the Lean controls.
    fn control(source: &str, model: &str) -> spock_ir::Program {
        at(&format!("formal/experimental/f0/frontend/{source}"), model)
    }

    /// A model of a file, named from the repository root.
    fn at(source: &str, model: &str) -> spock_ir::Program {
        let path = format!("{}/../../../{source}.spock", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        ready(Entry { path: &path, source: &text, root: &root, files: &Disk }, model)
    }

    fn ready(entry: Entry<'_>, model: &str) -> spock_ir::Program {
        let program = load(entry, model).unwrap();
        admit(&program, true).unwrap();
        program
    }

    fn names(program: &spock_ir::Program) -> Vec<&str> {
        listed(program).iter().map(|f| program.fns[f.index()].name.as_str()).collect()
    }

    /// One field of every state of a counterexample.
    fn trace(answer: Answer, field: &str) -> Vec<serde_json::Value> {
        match answer {
            Answer::Unsafe(states) => {
                states.as_array().unwrap().iter().map(|s| s["state"][field].clone()).collect()
            }
            _ => panic!("expected a counterexample"),
        }
    }

    fn states(answer: Answer) -> usize {
        match answer {
            Answer::Closed(set) => set["nodes"].as_array().unwrap().len(),
            _ => panic!("expected every state"),
        }
    }

    fn constrained(answer: &Answer) -> bool {
        match answer {
            Answer::Closed(set) => set["constrained"].as_bool().unwrap(),
            _ => panic!("expected every state"),
        }
    }

    #[test]
    fn the_exported_set_is_the_whole_reachable_set() {
        let plain = program("two_phase", "three_rms");
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let distinct = spock_engine::check(&plain, &options).distinct;
        assert_eq!(states(hunt(&plain, LIMIT as usize)) as u64, distinct);

        // Under a symmetry the check keeps one state of each class. The export keeps them all.
        let reduced = program("voting", "three_acceptors");
        assert!(!reduced.model.symmetry.is_empty());
        let classes = spock_engine::check(&reduced, &options).distinct;
        assert_eq!(states(hunt(&reduced, LIMIT as usize)), 599);
        assert!(classes < 599, "{classes}");
    }

    #[test]
    fn a_set_says_whether_it_is_constrained_and_none_is_exported_past_the_limit() {
        let options = Options { workers: 1, progress: false, ..Options::default() };
        for (source, model, bounded) in
            [("two_phase", "three_rms", false), ("find_highest", "mc", true)]
        {
            let program = program(source, model);
            assert_eq!(!program.model.constraints.is_empty(), bounded, "{source}");
            let answer = hunt(&program, LIMIT as usize);
            assert_eq!(constrained(&answer), bounded, "{source}");
            let all = states(answer);
            assert_eq!(all as u64, spock_engine::check(&program, &options).distinct, "{source}");
            assert_eq!(states(hunt(&program, all)), all, "{source}");
            assert!(matches!(hunt(&program, all - 1), Answer::Large { safe: true }), "{source}");
        }
    }

    #[test]
    fn a_step_that_breaks_a_listed_property_is_a_counterexample() {
        for (source, model, length) in [
            ("spock/examples/seat_reservations", "booking_overwritten", 3),
            ("spock/specs/history_idioms", "ship_held_step", 5),
        ] {
            let program = at(source, model);
            assert!(!listed(&program).is_empty(), "{model}");
            let Answer::Unsafe(found) = hunt(&program, LIMIT as usize) else {
                panic!("{model}: expected a counterexample");
            };
            assert_eq!(found.as_array().unwrap().len(), length, "{model}");
        }
        // The same machine without the bad step hands over its states.
        assert_eq!(
            states(hunt(&at("spock/examples/seat_reservations", "first_booking_wins"), usize::MAX)),
            9
        );
        // An empty setting asks for nothing, and an invariant that fails comes first.
        assert_eq!(states(hunt(&control("v11/controls/step_props", "empty"), usize::MAX)), 5);
        let broken = control("v11/controls/step_props", "bad_source");
        assert_eq!(trace(hunt(&broken, usize::MAX), "x"), [0, 1]);
    }

    #[test]
    fn a_false_property_gives_the_whole_step_and_a_faulting_one_only_its_source() {
        for (model, states) in
            [("false_first", vec![0, 3, 4]), ("faulting", vec![0, 3]), ("fault_first", vec![0, 3])]
        {
            let program = control("v11/controls/step_props", model);
            assert_eq!(trace(hunt(&program, usize::MAX), "x"), states, "{model}");
        }
    }

    #[test]
    fn a_failed_refinement_is_not_a_step_property() {
        let options = Options { workers: 1, progress: false, ..Options::default() };
        for (model, property) in [("unrefined", vec!["State::turns"]), ("unlisted", vec![])] {
            let program = control("cli/refining", model);
            // The front end lists the refinement among the step properties, and it is what fails.
            assert_eq!(program.model.step_properties.len(), property.len() + 1, "{model}");
            assert_eq!(names(&program), property, "{model}");
            let outcome = spock_engine::check(&program, &options).outcome;
            assert!(
                matches!(&outcome, Outcome::PropertyViolated { name, .. } if name.starts_with("refines ")),
                "{model}"
            );
            assert!(matches!(verdict(&program, &outcome), Answer::Unknown), "{model}");
            assert_eq!(states(hunt(&program, usize::MAX)), 3, "{model}");
        }
        // Both fail on one step. Only the property is reported.
        let both = control("cli/refining", "both");
        assert_eq!(names(&both), ["State::climbs"]);
        assert_eq!(trace(hunt(&both, usize::MAX), "n"), [0, 1, 2, 0]);
    }

    #[test]
    fn a_conclusion_accounts_for_every_step_property() {
        let steps = |names: &[&str]| {
            Some(Steps { position: 5, names: names.iter().map(|n| n.to_string()).collect() })
        };
        let full = |step_properties| Disposition::VerifiedFull {
            engine: Engine::Finite,
            semantics: Semantics::Current,
            step_properties,
        };
        let projected = |step_properties, omitted: &[&str]| Disposition::VerifiedProjected {
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: Scope {
                omitted: omitted.iter().map(|name| (name.to_string(), 5)).collect(),
                ..scope()
            },
            step_properties,
        };
        let refuted = |step_properties, omitted: &[&str], failure| Disposition::Refuted {
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: Scope {
                omitted: omitted.iter().map(|name| (name.to_string(), 5)).collect(),
                ..scope()
            },
            step_properties,
            failure,
            states: 3,
        };
        let expected = ["State::kept", "State::turns"];
        // A failing step has its place in the setting. A failing state needs none.
        for (kind, slot, placed) in [
            ("stepPropertyFalse", 1, true),
            ("stepPropertyFault", 0, true),
            ("stepPropertyFalse", 2, false),
            ("stepPropertyFault", 7, false),
            ("predicateFalse", 7, true),
        ] {
            let failure = json!({ kind: { "slot": slot } });
            let result = refuted(steps(&["kept", "turns"]), &[], failure.clone());
            assert_eq!(accounted(&result, &expected), placed, "{kind} {slot}");
            let left_out = refuted(None, &["step_properties"], failure);
            assert_eq!(accounted(&left_out, &expected), kind == "predicateFalse", "{kind} {slot}");
        }
        assert!(accounted(&full(steps(&["kept", "turns"])), &expected));
        assert!(accounted(&full(None), &[]) && accounted(&full(steps(&[])), &[]));
        assert!(accounted(&projected(None, &["step_properties"]), &expected));
        assert!(accounted(&projected(steps(&["kept", "turns"]), &["expect"]), &expected));
        // Left out silently, listed otherwise, and covered and omitted at once.
        assert!(!accounted(&full(None), &expected));
        assert!(!accounted(&projected(None, &["expect"]), &expected));
        for names in [&["kept"][..], &["turns", "kept"], &["kept", "turns", "kept"], &[]] {
            assert!(!accounted(&full(steps(names)), &expected), "{names:?}");
        }
        assert!(!accounted(&full(steps(&["kept"])), &[]));
        assert!(!accounted(&projected(steps(&["kept", "turns"]), &["step_properties"]), &expected));
    }

    /// A model that counts through `states` states and starts again.
    fn counter(states: u32) -> spock_ir::Program {
        let source = format!(
            "struct State {{ n: Int }}
impl State {{
    action init() -> State {{ State {{ n: 0 }} }}
    action next(self) -> State {{ State {{ n: (self.n + 1) % {states} }} }}
    fn small(self) -> Bool {{ self.n < {states} }}
}}
model counter {{
    init = State::init;
    next = State::next;
    invariants = [State::small];
}}
"
        );
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/counter.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        ready(Entry { path, source: &source, root: &root, files: &Disk }, "counter")
    }

    #[test]
    fn a_template_asks_its_predicates_of_the_model_under_proof() {
        let path = format!("{}/../../specs/voucher_transaction.spock", env!("CARGO_MANIFEST_DIR"));
        let source = std::fs::read_to_string(&path).unwrap();
        for model in ["redeem", "cancel", "transfer", "issue"] {
            let (text, name) = registered(&source, model).unwrap().unwrap().hint.unwrap();
            assert_eq!(name, TEMPLATE);
            assert!(text.contains(&format!("model template {{\n    ..{model};\n")), "{text}");
            // The binary sends the hint as one more model of the source.
            let ast = spock_syntax::parse(&format!("{source}\n{text}")).unwrap();
            assert!(spock_types::models(&ast).contains(&name));
        }
        assert!(instance("fn free() -> Bool { true }", "redeem").is_err());
    }

    #[test]
    fn the_registry_knows_a_source_by_its_bytes_and_its_model() {
        let path = format!("{}/../../specs/bakery.spock", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).unwrap();
        let found = registered(&text, "two_procs").unwrap().expect("a hint");
        assert_eq!(found.hint.expect("a text").1, "hint");
        assert!(registered(&text, "another").unwrap().is_none());
        assert!(registered(&format!("{text}\n"), "two_procs").unwrap().is_none());
        // The starts of this model are too many for a search in a test. It still compiles.
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        let program =
            load(Entry { path: &path, source: &text, root: &root, files: &Disk }, "two_procs");
        admit(&program.unwrap(), false).unwrap();
    }

    #[test]
    fn an_absent_answer_withholds_nothing_and_a_known_one_still_does() {
        let safe = Disposition::VerifiedFull {
            engine: Engine::Induction,
            semantics: Semantics::Current,
            step_properties: None,
        };
        assert!(contradiction(&safe, &Answer::Unknown).is_none());
        assert!(contradiction(&safe, &Answer::Unsafe(json!([]))).is_some());
    }

    #[test]
    fn no_request_raises_the_limit() {
        assert_eq!(LIMIT, 2_000);
        for (asked, limit) in [
            (None, LIMIT),
            (Some(1), 1),
            (Some(LIMIT), LIMIT),
            (Some(LIMIT + 1), LIMIT),
            (Some(u32::MAX), LIMIT),
        ] {
            assert_eq!(closure_limit(asked), limit, "{asked:?}");
        }
    }

    #[test]
    fn a_set_is_exported_at_the_limit_and_not_one_state_past_it() {
        for asked in [LIMIT as usize, usize::MAX] {
            assert_eq!(states(hunt(&counter(LIMIT), asked)), LIMIT as usize);
            assert!(matches!(hunt(&counter(LIMIT + 1), asked), Answer::Large { safe: true }));
        }
    }

    #[test]
    fn a_verdict_never_contradicts_the_engine() {
        let (engine, semantics) = (|| Engine::Finite, || Semantics::Current);
        let safe = [
            Disposition::VerifiedFull {
                engine: engine(),
                semantics: semantics(),
                step_properties: None,
            },
            Disposition::VerifiedFullConstrained {
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
                step_properties: None,
            },
            Disposition::VerifiedProjected {
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
                step_properties: None,
            },
        ];
        let refuted = Disposition::Refuted {
            engine: engine(),
            semantics: semantics(),
            scope: scope(),
            step_properties: None,
            failure: json!("deadlock"),
            states: 1,
        };
        let unverified = Disposition::Unverified { reason: "limit".into(), scope: None };
        let unsafe_ = Answer::Unsafe(json!([]));
        // What says that every state is safe, and what leaves some states out.
        let decided = [Answer::Safe, Answer::Closed(json!([])), Answer::Large { safe: true }];
        let open = [Answer::Unknown, Answer::Large { safe: false }];
        for result in &safe {
            assert!(contradiction(result, &unsafe_).is_some());
            assert!(decided.iter().chain(&open).all(|a| contradiction(result, a).is_none()));
        }
        assert!(decided.iter().all(|a| contradiction(&refuted, a).is_some()));
        assert!(contradiction(&refuted, &unsafe_).is_none());
        assert!(open.iter().all(|a| contradiction(&refuted, a).is_none()));
        for answer in decided.iter().chain(&open).chain([&unsafe_]) {
            assert!(contradiction(&unverified, answer).is_none());
        }
    }
}
