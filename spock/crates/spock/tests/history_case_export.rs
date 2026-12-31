//! F0027. Bind a fresh final case to its own coverage trace before quoting any values.
#![cfg(feature = "experimental-history-goals")]

use serde_json::{Value, json};
use spock_syntax::ast::{ExprKind, Item, ModelEntry};
use std::{env, fs, path::Path, process::Command};

fn run(dir: &Path, args: &[&str], code: i32) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir)
        .env("SPOCK_CACHE_DIR", dir.join("cache"))
        .args(args)
        .args(["--workers", "1", "--json"])
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    println!("{args:?} {:?} {stdout}", output.status.code());
    assert_eq!(output.status.code(), Some(code), "{}", String::from_utf8_lossy(&output.stderr));
    serde_json::from_str(&stdout).unwrap()
}

fn one<T>(mut items: impl Iterator<Item = T>) -> T {
    let item = items.next().unwrap();
    assert!(items.next().is_none());
    item
}

// Resolve these fixtures' two-part paths against the selected model. Compare the
// literal body slice, even when two predicates would agree on the whole trace.
fn source_goals(source: &str, name: &str) -> Vec<(String, String)> {
    let file = spock_syntax::parse(source).unwrap();
    let model = one(file.items.iter().filter_map(|i| match i {
        Item::Model(m) if m.name.text == name => Some(m),
        _ => None,
    }));
    let goals = one(model.entries.iter().filter_map(|e| match e {
        ModelEntry::Set { key, value, .. } if key.text == "covers" => Some(&value.kind),
        _ => None,
    }));
    let ExprKind::Seq(xs) = goals else { panic!("expected ordered goals") };
    xs.iter()
        .map(|x| {
            let ExprKind::Path(path) = &x.kind else { panic!("expected a path") };
            let [owner, method] = &path.segments[..] else { panic!("expected two names") };
            let (_, handler) = one(model
                .entries
                .iter()
                .filter_map(ModelEntry::handler)
                .filter(|(effect, _)| effect.text == owner.text));
            let implementation = one(file.items.iter().filter_map(|i| match i {
                Item::Impl(i) if i.ty.text == handler.text => Some(i),
                _ => None,
            }));
            let pred = one(implementation
                .items
                .iter()
                .filter(|f| f.is_spec && f.name.text == method.text));
            let block = &pred.body;
            let span = if block.stmts.is_empty() { block.tail.span } else { block.span };
            (path.text(), source[span.lo as usize..span.hi as usize].to_owned())
        })
        .collect()
}

fn same_inputs(case: &Value, trace: &[Value]) -> bool {
    let inputs = case["inputs"].as_array().unwrap();
    inputs.len() + 1 == trace.len()
        && inputs.iter().zip(&trace[1..]).all(|(input, step)| {
            input["expect"] == "taken"
                && step["action"].is_string()
                && step["args"].is_array()
                && input["action"] == step["action"]
                && input["args"] == step["args"]
        })
}

fn bind(case: &Value, history: &[Value], goals: &[(String, String)]) {
    let last = history.last().unwrap();
    assert_eq!(history.len(), goals.len());
    assert_eq!(case["family"], "history");
    assert_eq!(case["goal"], last["id"]);
    assert_eq!(case["action"], last["goal"]);
    assert_eq!(case["describes"], last["body"]);
    assert_eq!(case["stages"], last["stages"]);
    let stages = case["stages"].as_array().unwrap();
    assert_eq!(stages.len(), goals.len());
    let trace = last["trace"].as_array().unwrap();
    assert_eq!(trace[0].get("action"), Some(&Value::Null));
    assert_eq!(trace[0]["args"], json!([]));
    assert!(same_inputs(case, trace));
    let mut previous = 0;
    for (j, ((goal, body), entry)) in goals.iter().zip(history).enumerate() {
        let stage = &stages[j];
        assert_eq!(entry["status"], "reached");
        assert_eq!(entry["stage"], j + 1);
        assert_eq!(entry["goal"], goal.as_str());
        assert_eq!(entry["body"], body.as_str());
        assert_eq!(stage["goal"], entry["goal"]);
        assert_eq!(stage["id"], entry["id"]);
        assert!(!history[..j].iter().any(|e| e["id"] == entry["id"]));
        let index = stage["input_index"].as_u64().unwrap();
        assert_eq!(index.checked_sub(previous), Some(stage["depth"].as_u64().unwrap()));
        previous = index;
        let key = stage.get("key").unwrap();
        let keyed = entry["keyed"].as_bool().unwrap();
        assert!(if keyed { key.is_boolean() } else { key.is_null() });
        let carrier = entry["carrier"].as_str().unwrap();
        for (i, step) in trace.iter().enumerate() {
            let state = &step["state"];
            assert!(state["n"].is_i64(), "trace[{i}].state.n");
            let field = state.get(carrier).unwrap_or_else(|| panic!("trace[{i}].state.{carrier}"));
            let payload = if carrier == "#reads" { "#n" } else { "#value" };
            if keyed {
                let pairs = field.as_array().unwrap();
                assert!(!pairs.is_empty());
                for pair in pairs {
                    assert!(
                        pair[0].is_boolean() && pair[1][payload].is_i64(),
                        "{carrier}.{payload}"
                    );
                }
            } else {
                assert!(field[payload].is_i64(), "trace[{i}].state.{carrier}.{payload}");
            }
        }
    }
    assert_eq!(last.get("key"), stages.last().unwrap().get("key"));
    assert_eq!(previous, (trace.len() - 1) as u64);
}

fn export(dir: &Path, file: &Path, model: &str, seeds: &str, status: &str) -> Value {
    fs::create_dir(dir).unwrap();
    let spec = file.canonicalize().unwrap();
    let path = spec.to_str().unwrap();
    let source = fs::read_to_string(&spec).unwrap();
    let report = run(
        dir,
        &[
            "check",
            path,
            "--model",
            model,
            "--experimental-history-goals",
            "--cover",
            "history",
            "--history-seeds",
            seeds,
            "--cases",
            "cases",
        ],
        if status == "budget_exhausted" { 20 } else { 0 },
    );
    assert_eq!(report["spec"], path);
    assert_eq!(report["model"], model);
    assert_eq!(report["outcome"]["kind"], "ok");
    let history = report["coverage"]["history"].as_array().unwrap();
    let last = history.last().unwrap();
    assert_eq!(last["status"], status);
    fs::write(dir.join("report.json"), serde_json::to_vec(&report).unwrap()).unwrap();
    let filename = format!("{}.json", last["id"].as_str().unwrap());
    let target = dir.join("cases").join(&filename);
    if status != "reached" {
        assert!(!target.exists() && last.get("trace").is_none());
        return report;
    }
    let case: Value = serde_json::from_slice(&fs::read(target).unwrap()).unwrap();
    println!("final {filename} {case}");
    assert_eq!(case["spec"], path);
    assert_eq!(case["model"], model);
    assert_eq!(case["version"], 1);
    assert_eq!(case["source"], "generated");
    bind(&case, history, &source_goals(&source, model));
    let replay = run(dir, &["cases", "check", "cases"], 0);
    assert_eq!(replay["model"], model);
    assert_eq!(replay["cases"], history.len());
    assert_eq!(replay["conflicts"], json!([]));
    assert!(replay["agree"].as_array().unwrap().contains(&json!(filename)));
    assert_eq!(source, fs::read_to_string(spec).unwrap());
    report
}

#[test]
fn export_one_complete_witness_per_reached_ladder() {
    let temp = tempfile::tempdir().unwrap();
    let root = env::var_os("HITCASE_OUT").map_or_else(|| temp.path().join("out"), Into::into);
    fs::create_dir(&root).unwrap();
    let pairs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../ci/language_pairs/first");
    for stem in ["field", "keyed", "ladder"] {
        let file = pairs.join(format!("{stem}.spock"));
        let ok = format!("{stem}_ok");
        let bad = format!("{stem}_bad");
        export(&root.join(&ok), &file, &ok, "2", "reached");
        let miss = if stem == "ladder" { "budget_exhausted" } else { "unreachable" };
        export(&root.join(&bad), &file, &bad, "2", miss);
    }

    // As in history.rs, add the initial observation in a private copy.
    // Repeat it to exercise two distinct stages before the first input.
    let fork = include_str!("../../spock_engine/tests/fixtures/history_fork.spock");
    let file = root.join("fork.spock");
    fs::write(
        &file,
        fork.replace("Reads::started,", "Reads::empty, Reads::empty, Reads::started,"),
    )
    .unwrap();
    let result = export(&root.join("fork"), &file, "m", "2", "reached");
    let last = &result["coverage"]["history"][3];
    assert_eq!(last["stages"][0]["input_index"], 0);
    assert_eq!(last["stages"][1]["input_index"], 0);
    assert_eq!(last["trace"][1]["args"], json!([2]));
    let bounded = export(&root.join("bounded"), &file, "m", "1", "budget_exhausted");
    let first = &bounded["coverage"]["history"][2]["trace"][1];
    assert_eq!(first["args"], json!([1]));
    let path = root.join("fork/cases").join(format!("{}.json", last["id"].as_str().unwrap()));
    let case: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let mut crossed = last["trace"].as_array().unwrap().clone();
    crossed[1] = first.clone();
    assert!(!same_inputs(&case, &crossed));
    assert_eq!(crossed.last(), last["trace"].as_array().unwrap().last());
}

// An independently replayable action can reach the very same state. Agreement
// alone would accept the edit, so keep the original trace as a separate input.
#[test]
fn another_enabled_action_is_not_the_exported_action() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let file = root.join("twins.spock");
    let fork = include_str!("../../spock_engine/tests/fixtures/history_fork.spock");
    let finish = &fork[fork.find("action finish").unwrap()..fork.find("action next").unwrap()];
    let source = fork
        .replace("action next", &format!("{}action next", finish.replace("finish", "twin")))
        .replace("self.finish()", "self.finish(), self.twin()");
    fs::write(&file, source).unwrap();
    let dir = root.join("twins");
    let result = export(&dir, &file, "m", "2", "reached");
    let last = &result["coverage"]["history"][1];
    let path = dir.join("cases").join(format!("{}.json", last["id"].as_str().unwrap()));
    let mut case: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    case["inputs"][1]["action"] = match case["inputs"][1]["action"].as_str().unwrap() {
        "State::finish" => "State::twin".into(),
        "State::twin" => "State::finish".into(),
        other => panic!("unexpected terminal action {other}"),
    };
    fs::write(path, serde_json::to_vec(&case).unwrap()).unwrap();
    assert!(!same_inputs(&case, last["trace"].as_array().unwrap()));
    let replay = run(&dir, &["cases", "check", "cases"], 0);
    assert_eq!(replay["agree"].as_array().unwrap().len(), 2);
}
