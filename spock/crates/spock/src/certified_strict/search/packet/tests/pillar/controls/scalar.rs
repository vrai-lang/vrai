//! Private B1 profile. No installed claim or public result can be constructed here.
use super::*;

#[derive(Copy, Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum Challenge {
    Clean,
    Identity,
    Stale,
    Proof,
}

#[derive(Deserialize)]
#[serde(tag = "eligibility", deny_unknown_fields)]
enum Selected {
    #[serde(rename = "b1")]
    Scalar { enabled: bool, delta: u32 },
    #[serde(rename = "withhold")]
    Withheld { enabled: bool },
}

pub(super) fn decision(bytes: &[u8]) -> Result<Decision> {
    match serde_json::from_slice(bytes)? {
        Selected::Scalar { enabled, delta } => {
            ensure!(enabled && delta <= 1, "wrong B1 decision");
            Ok(Decision { enabled, eligibility: Eligibility::Scalar { delta } })
        }
        Selected::Withheld { enabled } => {
            Ok(Decision { enabled, eligibility: Eligibility::Withheld })
        }
    }
}

#[test]
fn checked_addresses() -> Result<()> {
    use spock_ir::{ConstId, Type};
    let no_bounds = [Type::Int, Type::Bool];
    assert_eq!(scalar_slot(2, generated_prefix(no_bounds.iter())?)?, 2);
    let two_bounds = [
        Type::Range { lo: ConstId(0), hi: ConstId(1) },
        Type::Range { lo: ConstId(0), hi: ConstId(2) },
    ];
    let delta = generated_prefix(two_bounds.iter())?;
    assert_eq!(scalar_slot(0, delta)?, 1);
    assert_eq!(scalar_slot(2, delta)?, 3);
    assert!(scalar_slot(u32::MAX, delta).is_err());
    assert!(scalar_slot(0, 2).is_err());
    assert!(generated_prefix([Type::Nat].iter()).is_err());
    Ok(())
}

fn exercise_scalar(host: &mut Host, parent: &Captured, challenge: Challenge) -> Result<()> {
    let plan = Plan::select(parent)?;
    assert_eq!(plan.expected, Issuer::Scalar);
    let expected = expected_identity(&parent.frozen)?;
    let bytes = serde_json::to_vec(&plan.shipment()?)?;
    let before = host.attempts.len();

    // A complete, coherent substitution still cannot select or call a provider.
    let mut other = serde_json::to_value(plan.shipment()?)?;
    for key in ["requested", "observed", "origin"] {
        if !other[key].is_null() {
            other[key]["run"] = json!("0".repeat(64));
        }
    }
    let trial = Plan { original: plan.original.clone(), ..plan };
    let rejected = trial.dispatch(&serde_json::to_vec(&other)?, |_, _| panic!("foreign dispatch"));
    assert_eq!(
        rejected.err().context("foreign nonce accepted")?.to_string(),
        "packet differs from assignment"
    );
    assert!(parent.frozen.ticket()?.attempt.get().is_none());

    let result = plan.dispatch(&bytes, |issuer, packet| {
        host.attempts.push(issuer);
        let (status, bytes) =
            host.exchange(Some(issuer), packet, false, Some((&expected, challenge)))?;
        ensure!(!status.budget, "unexpected budget response");
        Ok(Process {
            issuer: status.provider.context("missing process")?,
            exit: status.exit,
            digest: status.digest,
            bytes,
        })
    });
    assert_eq!(&host.attempts[before..], &[Issuer::Scalar]);
    let retry = Plan::select(parent)?;
    let repeated = retry.dispatch(&bytes, |_, _| panic!("retried provider"));
    assert_eq!(repeated.err().context("second attempt")?.to_string(), "provider already attempted");
    if challenge == Challenge::Clean {
        match (parent.frozen.selection.model.as_str(), result?) {
            ("die_hard", Answer::Invariant { name, occurrence: 0, slot: 1, trace_states: 7 })
                if name == "State::not_solved" => {}
            ("orbit", Answer::Closure { entries: 3 }) => {}
            _ => bail!("wrong full B1 result"),
        }
        // Re-seal corruptions against real returned bytes. No new provider attempt.
        let dir = host.root.join((host.next - 1).to_string());
        let raw = fs::read(dir.join("response"))?;
        let clean = Process {
            issuer: Issuer::Scalar,
            exit: 0,
            digest: sha256(&raw).map_err(failure)?,
            bytes: raw,
        };
        let control = Plan::select(parent)?;
        reply_controls(&control, &bytes, &clean)?;
        for change in [0, 1, 2, 3] {
            let mut reply: Reply = serde_json::from_slice(&clean.bytes)?;
            match &mut reply.result {
                Answer::Invariant { slot, occurrence, trace_states, .. } => match change {
                    0 => *slot = 0,
                    1 => *slot = 2,
                    2 => *trace_states -= 1,
                    _ => {
                        *occurrence = 1;
                        *slot = 2;
                    }
                },
                Answer::Closure { entries } => *entries += 1 + change,
                _ => bail!("unexpected deadlock"),
            }
            let mutated = serde_json::to_vec(&reply)?;
            let process = Process {
                issuer: Issuer::Scalar,
                exit: 0,
                digest: sha256(&mutated).map_err(failure)?,
                bytes: mutated,
            };
            assert!(control.check_reply(&control.check_packet(&bytes)?, &process).is_err());
        }
    } else {
        assert_eq!(result.err().context("accepted failed checker")?.to_string(), "provider failed");
    }
    println!(
        "{} {challenge:?} exit={:?} nonce={} packet={} attempts=1 claims=0",
        parent.frozen.selection.model,
        parent.output.status.code(),
        parent.frozen.run,
        sha256(&bytes).map_err(failure)?.as_str()
    );
    Ok(())
}

#[test]
fn scalar_dispatch() -> Result<()> {
    let root = PathBuf::from(std::env::var("PILLAR_SCRATCH")?);
    let install = PathBuf::from(std::env::var("VRAI_B3_INSTALL")?);
    let mut host = Host { root: root.clone(), next: 0, attempts: vec![], selectors: 0 };
    let mut seen = BTreeSet::new();
    for (model, challenge) in [
        ("die_hard", Challenge::Clean),
        ("orbit", Challenge::Clean),
        ("orbit", Challenge::Identity),
        ("orbit", Challenge::Stale),
        ("orbit", Challenge::Proof),
    ] {
        let file = root.join("fixtures").join(format!("{model}.spock"));
        let parent = once(&mut host, freeze(&install, &file, model)?)?;
        assert!(seen.insert(parent.frozen.run.clone()));
        exercise_scalar(&mut host, &parent, challenge)?;
    }
    for (file, model, exit, reason) in [
        ("two_phase_handshake.spock", "mc", 0, "#608"),
        ("probe.spock", "probe", 11, "no eligible provider"),
    ] {
        let parent = once(&mut host, freeze(&install, &root.join("fixtures").join(file), model)?)?;
        assert_eq!(parent.output.status.code(), Some(exit));
        assert!(seen.insert(parent.frozen.run.clone()));
        if exit == 11 {
            assert!(parent.frozen.scalar_replay()?);
        }
        assert_eq!(Plan::select(&parent).err().context("unexpected route")?.to_string(), reason);
        assert!(parent.frozen.ticket()?.attempt.get().is_none());
        println!("{model} exit={exit} {reason} attempts=0");
    }
    assert_eq!(host.selectors, 7);
    assert_eq!(host.attempts, [Issuer::Scalar; 5]);
    Ok(())
}
