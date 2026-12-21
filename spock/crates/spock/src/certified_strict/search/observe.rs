//! Decode the private event stream independently of the public answer.
use crate::certified_strict::search::{decode, input::Frozen, packet::Identity};
use crate::certified_strict::{python_digest, settings};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use spock_engine::{Outcome, Report};
use spock_ir::Value as Row;
use std::{
    collections::{BTreeMap, BTreeSet},
    process::Output,
};

pub(super) fn events<'a>(
    bytes: &'a [u8],
    files: &BTreeMap<String, String>,
    edges: &[Value],
    entry: &str,
    export: bool,
) -> Result<Vec<(&'a str, Value)>> {
    let mut result = Vec::new();
    let mut seen = BTreeSet::new();
    let mut passes = 0;
    for line in bytes.split(|c| *c == b'\n') {
        let Some(record) = line.strip_prefix(b"#273 ") else { continue };
        let (tag, raw) = std::str::from_utf8(record)?.split_once(' ').context("invalid event")?;
        let value = decode(raw.as_bytes())?;
        match tag {
            "imported" => {
                let pair = value.as_array().context("import")?;
                let [Value::String(path), Value::String(body)] = pair.as_slice() else {
                    bail!("malformed import")
                };
                ensure!(
                    path != entry && files.get(path) == Some(body) && seen.insert(path.clone()),
                    "import differs or repeats"
                );
            }
            "edges" => {
                ensure!(
                    value.as_array().map(Vec::as_slice) == Some(edges)
                        && seen.len() + 1 == files.len(),
                    "resolution or import set differs"
                );
                passes += 1;
                seen.clear();
            }
            "bindings" if export => result.push((tag, value)),
            "input" | "execution" | "row" | "result" | "ir" if !export => result.push((tag, value)),
            _ => bail!("unexpected capture event {tag}"),
        }
    }
    ensure!(passes > 0 && seen.is_empty(), "missing or unfinished graph read");
    Ok(result)
}

pub(super) struct Observation {
    pub identity: Identity,
    pub executed_ir: spock_report::evidence::Digest,
    pub report: Report,
    pub cover: Vec<Row>,
}

pub(super) fn observe(f: &Frozen, output: &Output, public: &Value) -> Result<Observation> {
    let inputs = &f.inputs;
    let s = &f.selection;
    let program = &inputs.program;
    let records = events(&output.stderr, &inputs.files, &inputs.edges, &s.entry, false)?;
    let [("input", input), ("execution", execution), frontier @ .., ("result", result), ("ir", ir)] =
        records.as_slice()
    else {
        bail!("missing, repeated or reordered search events")
    };
    ensure!(
        *input
            == json!({"entry": s.entry, "root": ".", "model": s.model,
        "source": inputs.files.get(&s.entry).context("entry")?}),
        "child input differs"
    );
    let loaded = inputs.before_properties.as_ref().unwrap_or(program);
    ensure!(*ir == serde_json::to_value(loaded)?, "loaded IR differs");
    ensure!(
        *execution
            == json!({
                "run": f.run, "program": program, "total_actions": program.total_actions,
                "check": true, "backend": "Vm", "workers": 1, "progress": false, "coi": false,
                "por": false, "max_distinct": null, "expected_distinct": null, "max_memory_bytes": null
            }),
        "executed program, derived actions or settings differ"
    );
    let report: Report = serde_json::from_value(result["report"].clone())?;
    ensure!(
        *result
            == json!({
                "run": f.run, "model": s.model, "files": program.files, "cached": false,
                "settings": settings(), "report": report,
                "continuation": crate::certified_strict::order::has_continuation(program)
            }),
        "result identity, shape or settings differ"
    );
    let stats = report.search.as_ref().context("no explicit search")?;
    ensure!(
        stats.seen.as_str() == "plain"
            && stats.distinct_by_depth == report.distinct_by_depth
            && report.unchecked.is_empty()
            && report.witnesses.is_empty()
            && report.distinct > 0,
        "incomplete or reduced result"
    );
    let mut cover = Vec::new();
    let mut unique = BTreeSet::new();
    for (tag, value) in frontier {
        ensure!(
            *tag == "row" && unique.insert(serde_json::to_vec(value)?),
            "unexpected or repeated cover event"
        );
        let row: Row = serde_json::from_value(value.clone())?;
        ensure!(
            matches!(&row, Row::Struct(id, fields) if *id == program.state && fields.len() == program.state_fields().len())
                && serde_json::to_value(&row)? == *value,
            "cover row shape"
        );
        cover.push(row);
    }
    match (&report.outcome, output.status.code()) {
        (Outcome::Ok, Some(0)) if f.capture_cover()? => {
            ensure!(u64::try_from(cover.len())? == report.distinct, "incomplete cover")
        }
        (Outcome::Ok, Some(0)) => ensure!(cover.is_empty(), "unexpected cover on refused source"),
        (Outcome::Deadlock { trace }, Some(11)) => {
            // Replay requires the exact chronological trace from this observed exit.
            ensure!(
                program.model.deadlock
                    && cover.is_empty()
                    && !trace.is_empty()
                    && trace.iter().all(|step| step.fields.len() == program.state_fields().len()),
                "unexpected deadlock or invalid trace"
            );
        }
        (Outcome::InvariantViolated { name, trace }, Some(12)) => {
            ensure!(
                cover.is_empty()
                    && !trace.is_empty()
                    && trace.iter().all(|step| step.fields.len() == program.state_fields().len())
                    && inputs
                        .inventory
                        .requests()
                        .iter()
                        .any(|r| r.key.name.qualified() == Some(name.as_str())),
                "invalid witness or unrequested name"
            );
        }
        _ => bail!("unsupported outcome or conflicting search exit"),
    }
    // Compare the CLI renderer's entire state and action projection, including the
    // order of values. The engine supplies the tagged values retained for replay.
    let mut expected =
        decode(spock_report::json::report(&s.entry, program, &report, None).as_bytes())?;
    expected["expected"] = json!("ok");
    expected["expectation_matched"] = json!(output.status.success());
    expected["passed"] = json!(output.status.success());
    expected["warnings"] = json!([]);
    ensure!(*public == expected, "public report differs from engine result");
    let identity = Identity::new(
        f,
        input["entry"].as_str().context("entry")?,
        result["model"].as_str().context("model")?,
        &json!([result["model"], ir["consts"], ir["types"]]),
        &result["settings"],
        result["run"].as_str().context("nonce")?,
    )?;
    let executed_ir =
        python_digest(&execution["program"]).map_err(crate::certified_strict::search::failure)?;
    Ok(Observation { report, cover, identity, executed_ir })
}
