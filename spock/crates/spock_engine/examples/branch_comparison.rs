//! Test oracle for the experimental branching proofs. The regular checker
//! stops at the first failure. Give each branching occurrence its own run
//! after lowering the complete source once, preserving all other checks.
use spock_engine::{Options, Outcome};
use spock_ir::Temporal;
use std::{env, fs};

fn compare(entry: &str, model: &str) -> Result<Vec<bool>, String> {
    let text = fs::read_to_string(entry).map_err(|e| e.to_string())?;
    let mut program = spock_types::load(entry, &text, Some(model)).map_err(|e| e.message)?;
    let properties = std::mem::take(&mut program.model.properties);
    if program.model.name != model
        || properties.is_empty()
        || properties.iter().any(|p| !matches!(p.formula, Temporal::Branch(_)))
    {
        return Err("expected a nonempty batch of branching properties".into());
    }

    let options = Options { workers: 1, ..Options::exact() };
    let mut answers = Vec::new();
    for property in properties {
        let expected = property.name.clone();
        program.model.properties = vec![property];
        let report = spock_engine::check(&program, &options);
        if !report.unchecked.is_empty() {
            return Err(format!("unchecked properties: {:?}", report.unchecked));
        }
        let holds = match report.outcome {
            Outcome::Ok => true,
            Outcome::TemporalViolated { name, .. } if name == expected => false,
            other => return Err(format!("{expected} preempted by {other:?}")),
        };
        eprintln!("{model} {expected}: {holds}, {} states", report.distinct);
        answers.push(holds);
    }
    Ok(answers)
}

fn main() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [entry, model] = args.as_slice() else {
        return Err("expected an entry file and a model".into());
    };
    let answers = compare(entry, model)?;
    println!("{}", serde_json::to_string(&answers).map_err(|e| e.to_string())?);
    Ok(())
}
