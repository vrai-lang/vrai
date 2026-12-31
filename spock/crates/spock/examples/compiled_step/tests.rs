use super::*;
use crate::{Checker, read_reply};
use serde_json::{Value, json};
use std::path::Path;
use std::process::Command;

fn compare_stock(file: &str, model: &str, want: &str) -> Result<Option<Kind>> {
    let result = Command::new("perl")
        .args(["-e", "alarm 30; exec @ARGV or die $!"])
        .arg(std::env::var("STEP_STOCK")?)
        .args([
            "check",
            file,
            "--model",
            model,
            "--workers",
            "1",
            "--max-distinct",
            "10000",
            "--no-gpu",
            "--no-cache",
            "--no-config",
            "--local",
            "--ignore-expect",
            "--json",
        ])
        .output()?;
    let code = result.status.code();
    let body: Value = serde_json::from_slice(&result.stdout).with_context(|| {
        format!("ordinary {model} {code:?} {}", String::from_utf8_lossy(&result.stderr))
    })?;
    ensure!(body["version"] == 1 && body["model"] == model, "wrong ordinary record {body}");
    let actual = body["outcome"]["kind"].as_str().context("missing outcome")?;
    println!("ORDINARY {model} {code:?} {} distinct={}", body["outcome"], body["distinct"]);
    ensure!(actual == want || want == "unknown", "ordinary drift {model} {want} {actual}");
    Ok(match (actual, code) {
        ("ok", Some(0)) => Some(Kind::Safe),
        ("step_property", Some(13)) => Some(Kind::Edge),
        ("invariant", Some(12)) => Some(Kind::State),
        ("error", Some(20)) if want == "unknown" && body["outcome"]["cause"] == "budget" => None,
        _ => bail!("unexpected ordinary result {actual} {code:?}"),
    })
}

fn refusal(call: &Call, d: Delivery, why: &str) {
    let err = d.verify_step(call).err().expect("accepted mutation");
    assert!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
    println!("PASS refused {why}");
}

fn edits(call: &Call, d: &Delivery, model: &str) -> Result<()> {
    let original: Value = serde_json::from_slice(&d.body)?;
    let edit = |field: &str, value: Value, why: &str| {
        let mut j = original.clone();
        *j.pointer_mut(field).unwrap() = value;
        refusal(call, Delivery { body: serde_json::to_vec(&j).unwrap(), status: d.status }, why);
    };
    match model {
        "skip" => {
            assert_eq!(original["answer"]["trace"][1]["a"][0], 2);
            edit("/answer/trace/1/a/0", json!(3), "foreign edge");
            edit("/answer/slot", json!(1), "wrong failure slot");
            edit("/request_id", json!("replaced"), "step request");
            edit("/schema_version", json!(3), "step schema");
            edit("/scope", json!("projected"), "scope shape");
            edit("/rules", json!([]), "step listing");
            edit("/rules", json!(vec!["x"; LIMIT + 1]), "oversized list");
            edit("/answer/trace", json!(vec![0; LIMIT + 1]), "oversized list");
            edit("/kind", json!({"edge":null}), "string");
            let mut j = original.clone();
            j.as_object_mut().unwrap().remove("expect");
            refusal(call, Delivery { status: 1, body: serde_json::to_vec(&j)? }, "missing field");
            j["expect"] = Value::Null;
            j["extra"] = Value::Null;
            refusal(call, Delivery { status: 1, body: serde_json::to_vec(&j)? }, "unknown field");
            refusal(call, Delivery { status: 0, body: d.body.clone() }, "wrong exit");
            let mut body = d.body.clone();
            body.push(0);
            refusal(call, Delivery { status: 1, body }, "reply frame");
            let mut body = br#"{"kind":"edge","#.to_vec();
            body.extend_from_slice(&d.body[1..]);
            refusal(call, Delivery { status: 1, body }, "duplicate field");
        }
        "back" => {
            let tr = original["answer"]["trace"].as_array().unwrap();
            assert_eq!(tr.len(), 3);
            edit("/answer/trace", json!(&tr[..2]), "rule did not fail");
        }
        "clamped_sequence" => {
            assert_eq!(original["answer"]["trace"][0]["a"][0], u64::MAX);
            edit("/answer/trace/1/a/1", json!(256), "machine integer range");
            edit("/answer/trace/1/a/0", json!(-1), "machine integer range");
            edit("/answer/trace/1/a/1", json!("255"), "machine integer");
            let overflow = String::from_utf8(d.body.clone())?.replacen(
                "18446744073709551615",
                "18446744073709551616",
                1,
            );
            refusal(
                call,
                Delivery { status: 1, body: overflow.into_bytes() },
                "machine integer range",
            );
            edit("/expect", json!(4), "wrong scope");
            let mut j = original.clone();
            j["scope"] = json!("full");
            j["expect"] = Value::Null;
            refusal(call, Delivery { status: 1, body: serde_json::to_vec(&j)? }, "wrong scope");
            let mut j = original;
            j["kind"] = json!("safe");
            j["answer"] = json!({"states":3,"edges":2});
            refusal(
                call,
                Delivery { status: 0, body: serde_json::to_vec(&j)? },
                "projected safety",
            );
        }
        "wrap_safe" => {
            edit("/answer/states", json!(LIMIT + 1), "cover limits");
            edit("/answer/edges", json!(LIMIT + 1), "cover limits");
            edit("/position", json!(4), "step listing");
        }
        _ => {}
    }
    Ok(())
}

fn exercise(checker: &Checker, row: &str) -> Result<Option<(Call, Delivery)>> {
    let parts: Vec<_> = row.split_whitespace().collect();
    let [key, file, model, want, scope] = parts[..] else { bail!("bad case {row}") };
    let path = std::env::var_os("STEP_REPO").map(|root| Path::new(&root).join(file));
    let file = path.as_deref().map_or(Some(file), Path::to_str).context("step path")?;
    let stock = compare_stock(file, model, want)?;
    let call = Call::bind(Snapshot::read(file, model)?)?;
    let delivery = checker.run(call.frame()?, 30_000)?;
    if delivery.status == 15 {
        let checked;
        let reason = if std::env::var_os("STEP_NATIVE").is_some() {
            let result = delivery.check_step(&call)?;
            checked = serde_json::from_str::<Value>(&result.json()?)?;
            ensure!(checked["outcome"]["refused"]["kind"] == "exhausted", "wrong refusal");
            checked["outcome"]["refused"]["reason"].as_str().context("missing refusal reason")?
        } else {
            std::str::from_utf8(&delivery.body)?
        };
        println!("RESULT {key} {model} refused {reason}");
        ensure!(
            stock.is_none()
                && reason
                    == "F0.V11.Compiled.StepJoin.Error.search (F0.V11.Compiled.FeedStop.reach (F0.V11.Compiled.ReachStop.steps))",
            "unexpected refusal"
        );
        return Ok(None);
    }
    let checked = delivery.verify_step(&call)?;
    let actual = checked.kind();
    ensure!(Some(actual) == stock, "WRONG {key} {actual:?} vs {stock:?}");
    let parsed: Reply = serde_json::from_slice(checked.bytes())?;
    ensure!(
        checked.projected() == (scope != "full") && parsed.expect == scope.parse().ok(),
        "scope drift"
    );
    println!(
        "RESULT {key} {model} {actual:?} steps@{} {:?} expect={:?} bytes={} stock={stock:?}",
        parsed.position,
        parsed.rules,
        parsed.expect,
        checked.bytes().len()
    );
    let verified =
        Delivery { status: delivery.status, body: delivery.body.clone() }.check_step(&call)?;
    ensure!(verified.json()?.as_bytes() == delivery.body, "published bytes changed");
    Ok(Some((call, delivery)))
}

fn mutations(mut call: Call, delivery: Delivery) -> Result<()> {
    let model = call.snapshot.program.model.name.as_str();
    let file = &call.snapshot.files[0].0;
    edits(&call, &delivery, model)?;
    if model == "skip" {
        // Same model and entry, independently frozen with a different root.
        let mut other = Snapshot::read(file, model)?;
        other.graph["root"] = json!("different");
        refusal(&Call::bind(other)?, delivery, "step request");
        call.snapshot.files[0].1.push(' ');
        assert_eq!(call.frame().unwrap_err().to_string(), "snapshot drift");
        println!("PASS snapshot bytes");
    }
    Ok(())
}

#[test]
#[ignore = "requires stock and native binaries supplied by the recipe"]
fn real_steps() -> Result<()> {
    let bad = ((REPLY + 1) as u32).to_be_bytes();
    assert_eq!(read_reply(&bad[..]).unwrap_err().to_string(), "reply too large");
    let checker =
        Checker::pin(Path::new(&std::env::var("STEP_CHECKER")?), &std::env::var("STEP_SHA")?)?;
    let data = std::fs::read_to_string(std::env::var("STEP_CASES")?)?;
    assert_eq!(data.lines().count(), 23);
    let mut failed = Vec::new();
    let mut controls = Vec::new();
    for row in data.lines() {
        match exercise(&checker, row) {
            Ok(Some((call, d)))
                if matches!(
                    call.snapshot.program.model.name.as_str(),
                    "skip" | "clamped_sequence" | "back" | "wrap_safe"
                ) =>
            {
                controls.push((call, d))
            }
            Ok(_) => {}
            Err(err) => {
                eprintln!("FAIL {row}: {err:#}");
                failed.push(row);
            }
        }
    }
    assert_eq!(controls.len(), 4, "missing mutation controls");
    for (call, d) in controls {
        mutations(call, d)?;
    }
    ensure!(failed.is_empty(), "failed cases {failed:?}");
    Ok(())
}
