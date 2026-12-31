use crate::{Checker, Delivery, Request, Snapshot};
use anyhow::{Context, Result};
use serde_json::{Value, json};

const ENTRY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/compiled_native/expect.spock");

#[test]
fn inherited_expect_reaches_plain_and_time() -> Result<()> {
    let mut errors = Vec::new();
    for (name, version) in [("state_fails", 1), ("time_fails", 3)] {
        let s = Snapshot::read(ENTRY, name)?;
        match s.request(ENTRY, name) {
            Ok(r) => assert_eq!(r.schema_version, version),
            Err(reason) => errors.push(format!("{name}: {reason}")),
        }
    }
    assert!(errors.is_empty(), "missing projected route {errors:?}");
    Ok(())
}

fn reject(r: &Request<'_>, body: &Value, status: i32, reason: &str) -> Result<()> {
    let delivery = Delivery { body: serde_json::to_vec(body)?, status };
    let failure = delivery.check(r).err().context("accepted a mutated answer")?;
    assert!(format!("{failure:#}").contains(reason), "wanted {reason}, got {failure:#}");
    println!("PASS {} rejected {failure:#}", r.model);
    Ok(())
}

fn native() -> Result<Checker> {
    Checker::pin(std::path::Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)
}

#[test]
#[ignore = "requires the real native executable"]
fn projected_answers_bind_omission_on_both_signs() -> Result<()> {
    let checker = native()?;
    for (model, position, status) in [
        ("state_hold", 0, 0),
        ("state_fails", 0, 1),
        ("time_hold", 2, 0),
        ("time_fails", 2, 1),
        ("time_last", 3, 1),
    ] {
        let s = Snapshot::read(ENTRY, model)?;
        let r = s.request(ENTRY, model)?;
        let delivery = checker.run(s.frame(&r)?, r.limits.timeout_ms)?;
        let value: Value = serde_json::from_slice(&delivery.body)?;
        assert_eq!(delivery.status, status, "{model} {value}");
        let checked = delivery.check(&r)?;
        assert_eq!(serde_json::from_str::<Value>(&checked.json()?)?, value);
        assert_eq!(value["scope"], "projected");
        assert_eq!(value["expect"], position);
        println!("PASS {model} {value}");

        let mut lost = value.clone();
        lost.as_object_mut().context("object")?.remove("expect");
        reject(&r, &lost, status, "missing field `expect`")?;
        for (key, fake, reason) in [
            ("expect", json!(position + 1), "wrong expect position"),
            ("scope", json!("full"), "lost projected scope"),
            ("grade", json!("met"), "unknown field"),
            ("duties", json!([]), "projected duties"),
            ("request_id", json!("alien"), "projected identity"),
        ] {
            let mut mutated = value.clone();
            mutated[key] = fake;
            reject(&r, &mutated, status, reason)?;
        }
        if r.schema_version == 3 {
            let mut shifted = value.clone();
            shifted["place"]["position"] = json!(position);
            reject(&r, &shifted, status, "projected property")?;
            let mut stale = value.clone();
            stale["labels"][0]["position"] = json!(position);
            reject(&r, &stale, status, "projected labels")?;
            reject(&r, &value, 1 - status, "projected time exit")?;
            if status == 1 {
                let mut open = value;
                open["finding"]["loop"]["back"] = json!(9999);
                reject(&r, &open, status, "WrongReturnIndex")?;
            }
        } else {
            reject(&r, &value, 1 - status, "projected exit mismatch")?;
            if status == 1 {
                let mut wrong = value;
                wrong["finding"]["violation"]["slot"] = json!(1);
                reject(&r, &wrong, status, "wrong failure slot")?;
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires the real native executable"]
fn invented_omission_cannot_change_a_full_reply() -> Result<()> {
    let checker = native()?;
    for (model, reason) in
        [("plain", "invalid reply schema"), ("time_plain", "family delivery: Malformed")]
    {
        let s = Snapshot::read(ENTRY, model)?;
        let r = s.request(ENTRY, model)?;
        let delivery = checker.run(s.frame(&r)?, r.limits.timeout_ms)?;
        let mut value: Value = serde_json::from_slice(&delivery.body)?;
        assert_eq!(delivery.status, 0, "{value}");
        delivery.check(&r)?;
        // The sole change to this real full answer is the invented slot.
        value["expect"] = json!(2);
        reject(&r, &value, 0, reason)?;
    }
    Ok(())
}

#[test]
#[ignore = "requires the real native executable"]
fn checker_also_rejects_a_filter_or_second_omission() -> Result<()> {
    let checker = native()?;
    for (model, donor, reason) in [
        ("filtered", "state_hold", "expect filters or admission"),
        ("time_filtered", "time_hold", "expect filters or admission"),
        ("extra", "state_hold", "additional omission"),
    ] {
        let s = Snapshot::read(ENTRY, model)?;
        let refusal = s.request(ENTRY, model).err().context("caller accepted mixed settings")?;
        assert!(
            refusal.to_string().contains(if model == "extra" { "inductive" } else { "Mixed" }),
            "{refusal:#}"
        );
        // Deliberately skip selection, sending the original graph and model
        // under the version that would apply without the extra setting.
        let other = Snapshot::read(ENTRY, donor)?;
        let r = s.prepare(ENTRY, model, other.selected()?)?;
        let answer = checker.run(s.frame(&r)?, r.limits.timeout_ms)?;
        assert_eq!(answer.status, 15);
        let body: Value = serde_json::from_str(&answer.check(&r)?.json()?)?;
        assert_eq!(body["outcome"]["refused"]["reason"], reason, "{body}");
        println!("PASS {model} caller={refusal:#} native={reason}");
    }
    Ok(())
}

#[test]
#[ignore = "requires the real native executable"]
fn smaller_limits_and_wrong_versions_cannot_recover_a_verdict() -> Result<()> {
    let checker = native()?;
    for (model, swapped) in [("state_hold", 3), ("time_hold", 1)] {
        let s = Snapshot::read(ENTRY, model)?;
        let mut limited = s.request(ENTRY, model)?;
        limited.limits.max_states = 1;
        limited.request_id = limited.id()?;
        let refused = checker.run(s.frame(&limited)?, limited.limits.timeout_ms)?;
        assert_eq!(refused.status, 15);
        let body: Value = serde_json::from_str(&refused.check(&limited)?.json()?)?;
        assert_eq!(body["outcome"]["refused"]["kind"], "exhausted", "{body}");

        let mut swapped_request = s.request(ENTRY, model)?;
        swapped_request.schema_version = swapped;
        swapped_request.request_id = swapped_request.id()?;
        assert!(
            s.frame(&swapped_request).unwrap_err().to_string().contains("route version mismatch")
        );
        let bytes = serde_json::to_vec(&swapped_request)?;
        let mut frame = u32::try_from(bytes.len())?.to_be_bytes().to_vec();
        frame.extend(bytes);
        let wrong = checker.run(frame, swapped_request.limits.timeout_ms)?;
        assert_eq!(wrong.status, 15);
        let body: Value = serde_json::from_str(&wrong.check(&swapped_request)?.json()?)?;
        assert_eq!(body["outcome"]["refused"]["reason"], "wrong version", "{body}");
        println!("PASS {model} state limit and wrong version");
    }
    Ok(())
}
