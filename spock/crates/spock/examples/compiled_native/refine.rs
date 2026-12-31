//! Full finite refinement. The request and the independent source plan
//! borrow the same frozen snapshot. No reply field chooses a model or map.
use crate::{
    Checked, Checker, Delivery, Envelope, Limits, Outcome, Request, Safe, Scope, Selection,
    Snapshot, WireValue,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::value::RawValue;
use spock_types::SourceRoot;
use std::path::Path;
use std::time::Duration;

// Reuse REFINEJOIN's ordered source binding, strict decoder and VM replay.
// The standalone driver's file reader, launcher and controls are not used.
#[allow(dead_code)]
#[path = "../compiled_refine_join/main.rs"]
mod join;

const POLICY: Limits =
    Limits { max_states: 4096, max_steps: 10_000, budget: 64 << 20, timeout_ms: 30_000 };

pub(crate) fn selected(s: &Snapshot) -> bool {
    // The fair route has first refusal. Never treat the generated predicates
    // of an unsupported combination as independently requested step rules.
    !s.program.model.refinements.is_empty()
}

pub(crate) struct Call<'a> {
    request: Request<'a>,
    plan: join::Plan<'a>,
}

impl<'a> Call<'a> {
    pub(crate) fn bind(s: &'a Snapshot, entry: &str, model: &str) -> Result<Self> {
        let mut request = s.prepare(entry, model, Selection::Refine)?;
        request.limits = POLICY;
        request.request_id = request.id()?;
        let root = SourceRoot::new(s.graph["root"].as_str().context("source root")?);
        let plan = join::Plan::bind(&s.trees, &root, &s.program, &request.request_id)?;
        Ok(Self { request, plan })
    }

    pub(crate) fn check(&self, delivery: Delivery) -> Result<(Box<RawValue>, u8)> {
        let r = &self.request;
        let l = &r.limits;
        ensure!(
            l.max_states == POLICY.max_states
                && l.max_steps == POLICY.max_steps
                && l.budget == POLICY.budget
                && l.timeout_ms == POLICY.timeout_ms,
            "refinement limits"
        );
        ensure!(
            r.schema_version == 7
                && r.request_id == r.id()?
                && r.model == r.snapshot.program.model.name,
            "refinement identity"
        );
        if delivery.status == 15 {
            let reply: Envelope = serde_json::from_slice::<WireValue>(&delivery.body)?.object()?;
            ensure!(
                reply.schema_version == 7
                    && reply.request_id == r.request_id
                    && reply.model == r.model
                    && reply.statement == "RefineStatementV11.Claim",
                "refusal identity"
            );
            let Outcome::Refused(why) = reply.outcome else { bail!("wrong refinement exit") };
            ensure!(!why.reason.is_empty(), "missing refusal reason");
            bail!("refinement refusal {:?}: {}", why.kind, why.reason);
        }
        let checked = self.plan.check(&delivery.body, delivery.status, r.snapshot.started)?;
        ensure!(checked.header()[1] == r.request_id, "refinement request changed");
        let status = match checked.finding() {
            join::Finding::Safe(n) => {
                Safe { scope: Scope::Full, duties: Vec::new(), states: *n }.validate(r)?;
                0
            }
            join::Finding::Start { .. } | join::Finding::Step { .. } => 1,
        };
        let body = serde_json::from_slice(&delivery.body)?;
        ensure!(
            r.snapshot.started.elapsed() < Duration::from_millis(l.timeout_ms),
            "refinement timeout"
        );
        Ok((body, status))
    }
}

pub(crate) fn run(
    s: &Snapshot,
    entry: &str,
    model: &str,
    program: &str,
    digest: &str,
) -> Result<Checked> {
    let call = Call::bind(s, entry, model).context("unsupported route: refinement")?;
    let checker = Checker::pin(Path::new(program), digest).context("checker setup")?;
    let frame = s.frame(&call.request)?;
    let remaining = POLICY
        .timeout_ms
        .checked_sub(u64::try_from(s.started.elapsed().as_millis())?)
        .filter(|ms| *ms > 0)
        .context("refinement timeout")?;
    eprintln!("request_id={} model={model} timeout_ms={remaining}", call.request.request_id);
    checker.run(frame, remaining)?.check_refine(&call)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    const ENTRY: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../formal/experimental/f0/frontend/compiled/refine_join/controls.spock"
    );

    fn checker() -> Result<Checker> {
        Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)
    }

    fn capture(checker: &Checker, call: &Call<'_>, status: u8) -> Result<Value> {
        let r = &call.request;
        let delivery = checker.run(r.snapshot.frame(r)?, r.limits.timeout_ms)?;
        assert_eq!(
            delivery.status,
            i32::from(status),
            "{}",
            String::from_utf8_lossy(&delivery.body)
        );
        let (raw, observed) = call.check(delivery)?;
        assert_eq!(observed, status);
        Ok(serde_json::from_str(raw.get())?)
    }

    fn send(call: &Call<'_>, reply: &Value, status: i32) -> Result<()> {
        let d = Delivery { status, body: serde_json::to_vec(reply)? };
        d.check_refine(call)?;
        Ok(())
    }

    fn refused(call: &Call<'_>, reply: &Value, status: i32, reason: &str) {
        let error = send(call, reply, status).unwrap_err();
        assert_eq!(error.to_string(), reason);
    }

    #[test]
    #[ignore = "requires the pinned binary from just check refine"]
    fn every_occurrence_and_origin_is_bound_to_the_frozen_request() -> Result<()> {
        let checker = checker()?;
        let s = Snapshot::read(ENTRY, "forward")?;
        let call = Call::bind(&s, ENTRY, "forward")?;
        let valid = capture(&checker, &call, 0)?;
        assert_eq!(valid[1], json!(["safe", 4]));
        let other = Snapshot::read(ENTRY, "shorter")?;
        let foreign = capture(&checker, &Call::bind(&other, ENTRY, "shorter")?, 0)?;
        refused(&call, &foreign, 0, "request binding");
        let mut crossed = foreign.clone();
        crossed[0][1] = valid[0][1].clone();
        refused(&call, &crossed, 0, "request binding");

        let mut lost = valid.clone();
        lost[0][8].as_array_mut().unwrap().pop();
        refused(&call, &lost, 0, "binding count");
        let mut swapped = valid.clone();
        swapped[0][8].as_array_mut().unwrap().swap(0, 1);
        refused(&call, &swapped, 0, "binding order");
        let mut repeated = valid.clone();
        repeated[0][8][1] = valid[0][8][0].clone();
        refused(&call, &repeated, 0, "binding order");
        let mut substituted = valid.clone();
        substituted[0][8][0] = foreign[0][8][0].clone();
        refused(&call, &substituted, 0, "target");
        for (index, replacement, reason) in [
            (0, json!(4), "binding order"),
            (2, json!(["flips"]), "target"),
            (3, valid[0][8][2][3].clone(), "mapping"),
            (4, json!("other.spock"), "target"),
            (5, json!("other.spock"), "mapping"),
            (6, json!("other.spock"), "actions"),
            (7, json!("other.spock"), "actions"),
        ] {
            let mut changed = valid.clone();
            changed[0][8][0][index] = replacement;
            refused(&call, &changed, 0, reason);
        }
        for (index, replacement, reason) in [
            (0, json!(9), "version"),
            (1, foreign[0][1].clone(), "request binding"),
            (3, json!("FairRefineStatementV11.Claim"), "scope"),
            (4, json!("filtered"), "scope"),
            (7, json!([]), "duties"),
        ] {
            let mut changed = valid.clone();
            changed[0][index] = replacement;
            refused(&call, &changed, 0, reason);
        }
        assert!(send(&call, &valid, 1).is_err());
        send(&call, &valid, 0)
    }

    #[test]
    #[ignore = "requires the pinned binary from just check refine"]
    fn equal_written_maps_still_have_distinct_indices() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("twice.spock");
        let src = std::fs::read_to_string(ENTRY)?;
        std::fs::write(&path, src.replacen("ladder via Point::flat", "ladder via Point::keep", 1))?;
        let entry = path.to_str().context("path")?;
        let s = Snapshot::read(entry, "forward")?;
        let call = Call::bind(&s, entry, "forward")?;
        let mut reply = capture(&checker()?, &call, 0)?;
        let labels = reply[0][8].as_array_mut().unwrap();
        assert_eq!(labels[0][2], labels[2][2]);
        assert_eq!(labels[0][3], labels[2][3]);
        labels.swap(0, 2);
        refused(&call, &reply, 0, "binding order");
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned binary from just check refine"]
    fn start_and_edge_require_the_right_exit_occurrence_and_vm_failure() -> Result<()> {
        let checker = checker()?;
        for (model, tag) in [("broken_start", "start"), ("broken_edge", "step")] {
            let s = Snapshot::read(ENTRY, model)?;
            let call = Call::bind(&s, ENTRY, model)?;
            let valid = capture(&checker, &call, 1)?;
            assert_eq!(valid[1][0], tag);
            assert!(send(&call, &valid, 0).is_err());
            let mut changed = valid.clone();
            changed[1][2] = json!(1);
            refused(&call, &changed, 1, "occurrence");
            changed[1][2] = json!(0);
            changed[1][0] = json!(if tag == "start" { "step" } else { "start" });
            refused(&call, &changed, 1, "failure shape");
            if tag == "step" {
                let mut prefix = valid.clone();
                prefix[1][3].as_array_mut().unwrap().pop();
                refused(&call, &prefix, 1, "unconfirmed refinement");
            }
            send(&call, &valid, 1)?;
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned binary from just check refine"]
    fn rehashed_limits_are_refused_on_both_sides() -> Result<()> {
        let checker = checker()?;
        let s = Snapshot::read(ENTRY, "forward")?;
        let mut call = Call::bind(&s, ENTRY, "forward")?;
        let valid = capture(&checker, &call, 0)?;
        for field in ["max_states", "max_steps", "budget", "timeout_ms"] {
            let r = &mut call.request;
            r.limits = POLICY;
            match field {
                "max_states" => r.limits.max_states -= 1,
                "max_steps" => r.limits.max_steps -= 1,
                "budget" => r.limits.budget -= 1,
                _ => r.limits.timeout_ms -= 1,
            }
            r.request_id = r.id()?;
            let d = checker.run(s.frame(r)?, r.limits.timeout_ms)?;
            assert_eq!(d.status, 15);
            let refusal: Envelope = serde_json::from_slice::<WireValue>(&d.body)?.object()?;
            assert_eq!(refusal.request_id, r.request_id);
            let Outcome::Refused(why) = refusal.outcome else { panic!("accepted {field}") };
            assert_eq!(why.reason, "refinement limits");
            refused(&call, &valid, 0, "refinement limits");
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned binary from just check refine"]
    fn imported_targets_with_identical_names_keep_their_own_actions() -> Result<()> {
        let checker = checker()?;
        let path =
            Path::new(ENTRY).with_file_name("imports").join("source.spock").canonicalize()?;
        let entry = path.to_str().context("source path")?;
        for (model, files) in
            [("both", ["level.spock", "bit.spock"]), ("reversed", ["bit.spock", "level.spock"])]
        {
            let s = Snapshot::read(entry, model)?;
            let call = Call::bind(&s, entry, model)?;
            let valid = capture(&checker, &call, 0)?;
            assert_eq!(valid[1], json!(["safe", 3]));
            for (index, file) in files.into_iter().enumerate() {
                let b = &valid[0][8][index];
                assert_eq!(b[0], 5);
                assert_eq!(b[1], index);
                assert_eq!(b[2][1], "main");
                assert_eq!(b[5], entry);
                for field in [4, 6, 7] {
                    assert_eq!(Path::new(b[field].as_str().unwrap()), path.with_file_name(file));
                }
            }
            // Keep indices, model and digest. Swap only the named destinations or origins.
            for (field, why) in [(2, "target"), (4, "target"), (6, "actions"), (7, "actions")] {
                let mut crossed = valid.clone();
                crossed[0][8][0][field] = valid[0][8][1][field].clone();
                crossed[0][8][1][field] = valid[0][8][0][field].clone();
                refused(&call, &crossed, 0, why);
            }
            send(&call, &valid, 0)?;
        }
        Ok(())
    }
}
