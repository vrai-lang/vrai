//! Private installed B1 route. A selector reserves capture capacity only.
//! Neither a packet nor a proposal can grant a dispatch.
use crate::certified_strict::search::{
    checker::HALT_GRAPH, decode, failure, input::Frozen, observe::Observation, reviewed_closure,
};
use crate::certified_strict::{order::has_continuation, python_digest, sha256};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use spock_engine::Outcome;
use spock_report::evidence::{Digest, Mandatory};
use std::{collections::BTreeSet, process::Output, sync::OnceLock};

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub(super) enum Issuer {
    #[serde(rename = "vrai.b1-source/1")]
    Scalar,
}

#[derive(Deserialize)]
#[serde(tag = "eligibility", deny_unknown_fields)]
enum Decision {
    #[serde(rename = "b1")]
    Scalar { enabled: bool, delta: u32 },
    #[serde(rename = "withhold")]
    Withhold { enabled: bool },
}

pub(super) struct Reservation {
    binding: Digest,
    enabled: bool,
    prefix: Option<u32>,
}

pub(super) struct Assignment {
    delta: u32,
    attempted: OnceLock<()>,
}

#[derive(Serialize)]
struct Source<'a> {
    graph: serde_json::Value,
    model: &'a str,
    options: &'a [(String, String)],
}

impl Reservation {
    // A positive disabled policy belongs to the pre-existing /1 driver.
    // A withheld enabled source never enters that driver.
    fn cover(&self) -> bool {
        !self.enabled || self.prefix.is_some()
    }
}

impl Frozen {
    fn retained_source(&self) -> Result<Vec<u8>> {
        let mut graph = self.inputs.graph.clone();
        graph.sort_all_objects();
        Ok(serde_json::to_vec(&Source {
            graph,
            model: &self.selection.model,
            options: &self.call.options,
        })?)
    }

    fn reservation_binding(&self, source: &[u8]) -> Result<Digest> {
        let seal = &self.checker.as_ref().context("missing checker")?.seal;
        ensure!(self.pins.get("checker") == Some(seal), "wrong checker pin");
        let data = serde_json::to_vec(&(sha256(source).map_err(failure)?, &self.run, &self.pins))?;
        sha256(&data).map_err(failure)
    }

    pub(super) fn reserved_b1(&self) -> bool {
        self.reservation.as_ref().is_some_and(|r| r.enabled)
    }

    pub(super) fn capture_cover(&self) -> Result<bool> {
        match &self.reservation {
            Some(reservation) => Ok(reservation.cover()),
            None => self.needs_cover(),
        }
    }
}

fn reservation(bytes: &[u8], binding: Digest) -> Result<Reservation> {
    decode(bytes)?;
    let (enabled, prefix) = match serde_json::from_slice(bytes)? {
        Decision::Scalar { enabled, delta } => {
            ensure!(enabled && delta <= 1, "invalid B1 policy or generated prefix");
            (enabled, Some(delta))
        }
        Decision::Withhold { enabled } => (enabled, None),
    };
    Ok(Reservation { binding, enabled, prefix })
}

pub(super) fn reserve(f: &Frozen) -> Result<Option<Reservation>> {
    let Some(checker) = f.checker.as_ref().filter(|c| c.has_b1()) else { return Ok(None) };
    // The two independently pinned enabled routes retain their original contracts.
    let graph = f.graph_digest(&f.selection.entry)?;
    if reviewed_closure(&f.selection.model, graph.as_str())
        || (checker.deadlock_replay
            && f.selection.entry == "halt.spock"
            && f.selection.model == "halt"
            && graph.as_str() == HALT_GRAPH)
    {
        return Ok(None);
    }
    let source = f.retained_source()?;
    let binding = f.reservation_binding(&source)?;
    let response = checker.select_b1(&source);
    f.recheck()?;
    Ok(Some(reservation(&response?, binding)?))
}

// All bounded scalar fields contribute to one generated predicate. Check
// this independently on the validated program whose digest matched execution.
fn generated_prefix<'a>(fields: impl Iterator<Item = &'a spock_ir::Type>) -> Result<u32> {
    use spock_ir::Type;
    let mut delta = 0;
    for ty in fields {
        match ty {
            Type::Bool | Type::Int => {}
            Type::Range { .. } => delta = 1,
            _ => bail!("unexpected B1 state type"),
        }
    }
    Ok(delta)
}

pub(super) fn assign(
    f: &Frozen,
    observed: &Observation,
    output: &Output,
) -> Result<Option<Assignment>> {
    let Some(r) = &f.reservation else { return Ok(None) };
    let program = &f.inputs.program;
    let no_cover = f.env.get("VRAI_CAPTURE_NO_COVER").map(String::as_str);
    ensure!(
        r.binding == f.reservation_binding(&f.retained_source()?)?
            && no_cover == (!r.cover()).then_some("1")
            && f.env.get("VRAI_CAPTURE") == Some(&f.run)
            && observed.identity == f.expected_identity()?
            && r.enabled == program.model.deadlock
            && python_digest(&serde_json::to_value(program)?).map_err(failure)?
                == observed.executed_ir,
        "B1 reservation, execution or invocation changed"
    );
    let Some(delta) = r.prefix else { return Ok(None) };
    if has_continuation(program) {
        return Ok(None);
    }
    ensure!(
        program.model.refinements.is_empty()
            && !f.inputs.inventory.requests().is_empty()
            && f.inputs.inventory.mandatory()
                == &BTreeSet::from([
                    Mandatory::Initialization,
                    Mandatory::TypeChecks,
                    Mandatory::Deadlock
                ])
            && generated_prefix(program.state_fields().iter().map(|field| program.ty(field.ty)))?
                == delta,
        "B1 inventory differs from executed program"
    );
    match (&observed.report.outcome, output.status.code()) {
        (Outcome::Ok, Some(0)) => ensure!(
            observed.report.distinct > 0
                && u64::try_from(observed.cover.len())? == observed.report.distinct,
            "missing B1 cover"
        ),
        (Outcome::InvariantViolated { trace, .. }, Some(12)) => {
            ensure!(!trace.is_empty() && observed.cover.is_empty(), "invalid B1 replay")
        }
        (Outcome::Deadlock { .. }, Some(11)) => return Ok(None),
        _ => bail!("unexpected B1 exit or outcome"),
    }
    Ok(Some(Assignment { delta, attempted: OnceLock::new() }))
}

impl Assignment {
    pub(super) fn begin(&self) -> Result<()> {
        ensure!(self.attempted.set(()).is_ok(), "B1 provider already attempted");
        Ok(())
    }

    pub(super) fn matches_site<'a>(
        &self,
        mut names: impl Iterator<Item = &'a spock_report::evidence::RequestName>,
        actual: &str,
        occurrence: u32,
        slot: u32,
    ) -> Result<bool> {
        let first = names.position(|name| name.qualified() == Some(actual));
        let physical = occurrence.checked_add(self.delta).context("B1 physical slot overflow")?;
        Ok(first == Some(usize::try_from(occurrence)?) && slot == physical)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use spock_ir::{ConstId, Type};
    use spock_report::evidence::{QualifiedName, RequestName};

    #[test]
    fn selector_limits_and_policy_are_closed() -> Result<()> {
        let binding = sha256(b"source").map_err(failure)?;
        let classify = |bytes: &[u8]| reservation(bytes, binding.clone());
        // The selector is a foreign Lean output, including malformed cases.
        let selected = classify(br#"{"eligibility":"b1","enabled":true,"delta":0}"#)?;
        assert!(selected.cover());
        assert_eq!(selected.prefix, Some(0));
        let withheld = classify(br#"{"eligibility":"withhold","enabled":true}"#)?;
        assert!(!withheld.cover());
        assert_eq!(withheld.prefix, None);
        let legacy = classify(br#"{"eligibility":"withhold","enabled":false}"#)?;
        assert!(legacy.cover());
        assert!(!legacy.enabled && legacy.prefix.is_none());
        for input in [
            r#"{"eligibility":"b1","enabled":false,"delta":1}"#,
            r#"{"eligibility":"b1","enabled":true,"delta":2}"#,
            r#"{"eligibility":"b1","enabled":true,"delta":-0}"#,
            r#"{"eligibility":"b1","enabled":true,"delta":1,"delta":1}"#,
            r#"{"eligibility":"withhold","enabled":true,"delta":0}"#,
            r#"{"eligibility":"recording","enabled":true}"#,
        ] {
            assert!(classify(input.as_bytes()).is_err(), "{input}");
        }
        Ok(())
    }

    #[test]
    fn shared_range_prefix_and_first_failure_are_exact() -> Result<()> {
        let bounded = Type::Range { lo: ConstId(0), hi: ConstId(1) };
        let delta = generated_prefix([&bounded, &Type::Int, &bounded].into_iter())?;
        assert_eq!(delta, 1);
        assert_eq!(generated_prefix([&Type::Int, &Type::Bool].into_iter())?, 0);
        assert!(generated_prefix([&Type::Rational].into_iter()).is_err());
        let names = ["State::p", "State::q", "State::q"]
            .map(|name| RequestName::Named(QualifiedName::parse(name).unwrap()));
        let a = Assignment { delta, attempted: OnceLock::new() };
        assert!(a.matches_site(names.iter(), "State::q", 1, 2)?);
        assert!(!a.matches_site(names.iter(), "State::q", 1, 1)?);
        assert!(!a.matches_site(names.iter(), "State::q", 2, 3)?);
        assert!(a.matches_site(names.iter(), "State::q", u32::MAX, 0).is_err());
        a.begin()?;
        assert!(a.begin().is_err());
        Ok(())
    }
}
