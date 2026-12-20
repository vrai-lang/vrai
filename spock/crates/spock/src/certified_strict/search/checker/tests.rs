//! Exercise failure handling at the checker process boundary without a proof.
//! Only these tests can construct a child outside the pinned installation.
use super::*;
use crate::certified_strict::search::report;
use serde_json::json;

fn claim(capture: &Captured, result: Answer) -> Result<Claim> {
    Ok(Claim {
        schema: "vrai.rust-search-claim/1".into(),
        input: capture.stage()?.check(capture)?,
        run: capture.frozen.run.clone(),
        model: capture.frozen.selection.model.clone(),
        result,
    })
}

fn refused(c: &Captured, label: &str, err: anyhow::Error, reason: &str) {
    assert!(err.to_string().contains(reason), "{label}: unexpected {err:#}");
    let engine = json!({"exit": c.output.status.code(), "report": c.public});
    let (exit, out) = report(Err(&err), Some(engine.clone()));
    assert_eq!(exit, 150);
    assert_eq!(out["engine"], engine);
    assert_eq!(out["verdict"], "evidence_failure");
    assert_eq!(out["evidence"], serde_json::Value::Null);
    assert!(out.get("claim").is_none());
    println!("rejected {label}: {err}");
}

fn transport(c: &Captured, bytes: &[u8], mode: &str, label: &str, reason: &str) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().canonicalize()?;
    let stage = c.stage()?;
    let input = stage.check(c)?;
    fs::write(root.join("payload"), bytes)?;
    fs::write(root.join("mode"), mode)?;
    fs::write(
        root.join("rust_search_check.py"),
        r#"
from hashlib import sha256
from pathlib import Path
import signal
import sys
root = Path(__file__).parent
mode = (root / "mode").read_text()
data = (root / "payload").read_bytes()
reply = Path("claim.json")
if mode == "indirect":
    reply.symlink_to(root / "payload")
elif mode != "withhold":
    reply.write_bytes(data)
if mode != "silent":
    print("claim-sha256", sha256(data).hexdigest(), file=sys.stderr)
if mode == "rewrite":
    reply.write_bytes(data.replace(b'"slot":0', b'"slot":1'))
print("certified", flush=True)
if mode == "killed":
    signal.raise_signal(signal.SIGKILL)
if mode == "extra":
    print("certified")
sys.exit(1 if mode == "failed" else 0)
"#,
    )?;
    if mode == "prior" {
        fs::write(stage.directory.path().join("claim.json"), bytes)?;
    }
    let checker = Checker {
        root,
        python: PathBuf::from("/usr/bin/python3"),
        seal: sha256(b"transport test").map_err(failure)?,
    };
    let err = checker.verify(c, &stage, input).err().expect(label);
    if mode == "withhold" {
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
    }
    refused(c, label, err, reason);
    Ok(())
}

fn replay(name: &str, occurrence: u32, slot: u32, trace_states: usize) -> Answer {
    Answer::Invariant { name: name.into(), occurrence, slot, trace_states }
}

fn contradict(c: &Captured, result: Answer, label: &str, reason: &str) -> Result<()> {
    // Require the specific contradiction before looking for an installation
    // pin or a successful verifier. No process is attested by this test.
    let err = c.accepted(claim(c, result)?, CheckerVerdict::not_run()).expect_err(label);
    refused(c, label, err, reason);
    Ok(())
}

// Use the installed CLI's real 34-state receipt on a second search of
// the same graph. The test child only transports the reply and its hash.
pub(in crate::certified_strict::search) fn stale_receipt(c: &Captured) -> Result<()> {
    let report = decode(&fs::read(std::env::var("VRAI_B3_PRIOR")?)?)?;
    let mut prior: Claim = serde_json::from_value(report["claim"].clone())?;
    let identity = &report["evidence"]["identity"];
    let mut current = claim(c, Answer::Closure { entries: 34 })?;
    assert_eq!(report["verdict"], "certified");
    assert_eq!(identity["graph"], c.observed.identity.graph.as_str());
    assert_eq!(identity["settings"], c.observed.identity.settings.as_str());
    let checker = c.frozen.checker.as_ref().expect("sealed installation");
    assert_eq!(identity["tools"]["checker"], checker.seal.as_str());
    assert_eq!(identity["invocation"], prior.run);
    assert_eq!(report["evidence"]["certification"]["receipt"], prior.input.as_str());
    assert_eq!(prior.model, current.model);
    assert_eq!(prior.schema, current.schema);
    assert!(matches!(prior.result, Answer::Closure { entries: 34 }));
    assert_ne!(prior.run, current.run);
    assert_ne!(prior.input, current.input);
    let reject = |reply: &Claim, label| {
        transport(c, &serde_json::to_vec(reply)?, "reseal", label, "reply identity differs")
    };
    reject(&prior, "stale tcommit receipt")?;
    std::mem::swap(&mut prior.run, &mut current.run);
    reject(&prior, "stale tcommit digest")?;
    reject(&current, "stale tcommit nonce")
}

pub(in crate::certified_strict::search) fn replies(one: &Captured, two: &Captured) -> Result<()> {
    let name = "State::no_lost_update";
    let original = claim(two, replay(name, 0, 0, 5))?;
    let bytes = serde_json::to_vec(&original)?;
    for (mode, reason) in [
        ("prior", "unexpected prior reply"),
        ("failed", "B1/B2 verifier Some(1)"),
        ("killed", "B1/B2 verifier None"),
        ("withhold", ""),
        ("extra", "B1/B2 verifier Some(0)"),
        ("indirect", "missing or indirect checked reply"),
        ("silent", "reply differs from checker process"),
        ("rewrite", "reply differs from checker process"),
    ] {
        transport(two, &bytes, mode, &format!("checker reply {mode}"), reason)?;
    }
    let other = claim(one, Answer::Closure { entries: 3 })?;
    for label in ["schema", "input", "model", "run"] {
        let mut changed = claim(two, replay(name, 0, 0, 5))?;
        match label {
            "schema" => changed.schema.push('0'),
            "input" => changed.input = other.input.clone(),
            "model" => changed.model = other.model.clone(),
            _ => changed.run = other.run.clone(),
        }
        let resealed = serde_json::to_vec(&changed)?;
        assert_ne!(bytes, resealed);
        transport(
            two,
            &resealed,
            "reseal",
            &format!("resealed reply {label}"),
            "reply identity differs",
        )?;
    }
    let malformed =
        |payload: &[u8], label, reason| transport(two, payload, "reseal", label, reason);
    let mut unknown = serde_json::to_value(&original)?;
    unknown["result"]["witness"] = json!(null);
    malformed(&serde_json::to_vec(&unknown)?, "extra reply field", "unknown field")?;
    let mut wrong_type = serde_json::to_value(&original)?;
    wrong_type["result"]["slot"] = json!(false);
    malformed(&serde_json::to_vec(&wrong_type)?, "boolean slot", "invalid type")?;
    let duplicated = std::str::from_utf8(&bytes)?.replace("\"slot\":0", "\"slot\":1,\"slot\":0");
    malformed(duplicated.as_bytes(), "duplicate reply slot", "duplicate JSON key")?;

    let crossed = "checked conclusion contradicts the engine";
    contradict(one, replay(name, 0, 0, 5), "replay for closure", crossed)?;
    contradict(two, Answer::Closure { entries: 5 }, "closure for replay", crossed)?;
    contradict(one, Answer::Closure { entries: 2 }, "partial closure", "wrong closure count")?;
    contradict(two, replay(name, 1, 1, 5), "extra occurrence", "unrequested occurrence")?;
    let mismatch = "replay does not identify this request and trace";
    contradict(two, replay("State::valid", 0, 0, 5), "wrong failure", mismatch)?;
    contradict(two, replay(name, 0, 2, 5), "impossible generated prefix", mismatch)?;
    contradict(two, replay(name, 0, 0, 4), "truncated reply trace", mismatch)
}
