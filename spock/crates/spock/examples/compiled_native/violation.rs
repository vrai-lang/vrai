//! Validate a single refutation against the original request. The pinned
//! Lean checker owns the property, fairness and closed graph. Replay every
//! concrete observation independently, including the loop-closing move.
use crate::joint::{Reply, Route};
use crate::{Constructor, Replay, Request, WireValue, event, fields};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use spock_engine::{Backend, trace};
use spock_ir::{Seen, Trace};
use std::time::Duration;

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Loop,
    Step,
    Start,
    Path,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Finding {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: String,
    scope: String,
    finding: String,
    base_safety: String,
    other_requirements: String,
    key: String,
    position: usize,
    index: usize,
    method: String,
    #[serde(deserialize_with = "crate::string_tag")]
    kind: Kind,
    #[serde(deserialize_with = "crate::objects")]
    trace: Vec<Constructor>,
    #[serde(deserialize_with = "Option::deserialize")]
    back: Option<usize>,
}

impl Reply {
    pub(crate) fn violation(&self, r: &Request<'_>, body: &[u8]) -> Result<Box<RawValue>> {
        let wire: WireValue = serde_json::from_slice(body)?;
        let f: Finding = wire.object().context("wrong joint exit")?;
        ensure!(
            f.schema_version == self.schema_version
                && f.request_id == r.request_id
                && f.model == self.model,
            "violation identity"
        );
        ensure!(
            f.scope == "one_occurrence"
                && f.finding == "violation"
                && f.base_safety == "unproved_by_refutation"
                && f.other_requirements == "undecided",
            "violation scope"
        );
        let duty = self.schema_version == Route::Duty as u8;
        let branch = self.schema_version == Route::Branch as u8;
        match f.kind {
            Kind::Step => {
                let (pos, index, method) = self.steps.get(f.index).context("step index")?;
                ensure!(
                    (duty || branch)
                        && f.statement == "StepStatementV11.Claim"
                        && f.key == "step_properties"
                        && (f.position, f.index, &f.method) == (*pos, *index, method),
                    "step occurrence"
                );
            }
            Kind::Loop | Kind::Path | Kind::Start => {
                let slot = self.keys.get(f.index).context("property index")?;
                ensure!(
                    (if f.kind == Kind::Loop { duty } else { branch })
                        && f.statement == self.statement
                        && f.key == "properties"
                        && (f.position, f.index) == (slot.position, slot.index)
                        && self.properties.get(f.index) == Some(&f.method),
                    "property occurrence"
                );
            }
        }
        f.replay(r, if duty { 10000 } else { 4096 })?;
        ensure!(
            r.snapshot.started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
            "joint timeout"
        );
        Ok(wire.0)
    }
}

impl Finding {
    fn replay(&self, r: &Request<'_>, limit: usize) -> Result<()> {
        let n = self.trace.len();
        let linear = self.kind == Kind::Loop;
        ensure!(
            n > usize::from(self.kind == Kind::Step)
                && n <= limit.min(r.limits.max_states)
                && n - 1 + usize::from(linear) <= r.limits.max_steps
                && (self.kind != Kind::Start || n == 1)
                && self.back.is_some() == linear,
            "witness shape"
        );
        let p = &r.snapshot.program;
        ensure!(p.model.hidden.is_empty(), "hidden observation");
        let mut events = Vec::with_capacity(n + 1);
        for (i, s) in self.trace.iter().enumerate() {
            ensure!(s.k == 0, "state constructor");
            let args = fields(p, &s.a, p.state_fields())?;
            events.push(event(i, Seen::Fields(args.into_iter().map(Seen::Is).collect()))?);
        }
        if let Some(back) = self.back {
            let target = events.get(back).context("loop index")?.state.clone();
            events.push(event(n, target)?);
            // Include even the final stutter of a one-state cycle.
            let mut previous = None;
            for e in &mut events {
                e.stutter = previous == Some(&e.state);
                previous = Some(&e.state);
            }
        }
        // Preserve initialization and all state and edge checks. A property
        // monitor must never terminate replay before the final observation.
        let mut probe = p.clone();
        probe.model.properties.clear();
        let opts = trace::Options { max_states: limit.min(r.limits.max_states) };
        let mut vm = trace::Session::open_on(&probe, &opts, Backend::Vm)
            .map_err(|_| anyhow::anyhow!("trace setup"))?;
        if matches!(self.kind, Kind::Start | Kind::Path) {
            // A path uses raw Next. The VM also permits implicit stuttering,
            // so require an actual self-edge for each repeated observation.
            let mut previous = None;
            for e in &events {
                if previous == Some(&e.state) {
                    let steps = vm
                        .enabled_steps(opts.max_states)
                        .map_err(|_| anyhow::anyhow!("branch edge limit"))?;
                    ensure!(
                        steps.into_iter().any(|step| Seen::Fields(
                            step.next_state.fields.into_iter().map(Seen::Is).collect()
                        ) == e.state),
                        "foreign self-edge"
                    );
                }
                ensure!(matches!(vm.push(e), Ok(1)), "foreign branch path");
                previous = Some(&e.state);
            }
            return Ok(());
        }
        let trace = Trace { events, ..Default::default() };
        let report = vm.validate(&trace);
        match (&report.outcome, self.kind) {
            (Replay::Matches { .. }, Kind::Loop) => {}
            (Replay::PropertyViolated { at, name, .. }, Kind::Step) => {
                let index = p
                    .model
                    .step_properties
                    .iter()
                    .position(|id| p.fns.get(id.index()).is_some_and(|f| f.name == *name));
                ensure!(*at == n - 1 && index == Some(self.index), "wrong failing step");
            }
            (Replay::Diverges { .. }, _) => bail!("foreign trace"),
            _ => bail!("unconfirmed witness"),
        }
        let behavior = report.outcome.behavior();
        ensure!(
            behavior.len() == trace.events.len()
                && behavior.iter().zip(&trace.events).enumerate().all(|(i, (m, e))| {
                    m.event == Some(i) && (i == 0 || m.state.action.is_none() == e.stutter)
                }),
            "unrecorded step"
        );
        Ok(())
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::{Delivery, Snapshot};

    #[test]
    #[ignore = "needs the actual pinned checker replies from violations/justfile"]
    fn checked_refutations() -> Result<()> {
        let cases: Vec<(String, Finding)> =
            serde_json::from_slice(&std::fs::read(std::env::var("REFUTATIONS")?)?)?;
        let mut tested = [false; 4];
        for (entry, answer) in &cases {
            let snapshot = Snapshot::read(entry, &answer.model)?;
            let route = crate::joint::select(&snapshot).context("missing route")?;
            let r = snapshot.joint(entry, &answer.model, route)?;
            let deliver = |f: &Finding, status| {
                Delivery { status, body: serde_json::to_vec(f).unwrap() }.check(&r)
            };
            let checked = deliver(answer, 1)?;
            assert_eq!(checked.json()?, serde_json::to_string(answer)?);
            assert!(deliver(answer, 0).is_err());
            let foreign = cases
                .iter()
                .find(|(_, other)| {
                    other.schema_version == answer.schema_version && other.model != answer.model
                })
                .context("need another answer for this route")?;
            let refuse = |value: &Finding, expected: &str| {
                let error = deliver(value, 1).err().expect("accepted changed reply");
                assert_eq!(error.to_string(), expected);
                println!("REFUSED {} {expected}", answer.model);
            };
            refuse(&foreign.1, "violation identity");
            let change = |reason: &str, edit: fn(&mut Finding)| {
                let mut f = serde_json::from_slice(&serde_json::to_vec(answer).unwrap()).unwrap();
                edit(&mut f);
                refuse(&f, reason);
            };
            let occurrence =
                if answer.kind == Kind::Step { "step occurrence" } else { "property occurrence" };
            change(occurrence, |v| v.position += 1);
            change(occurrence, |v| v.method.clear());
            change("violation scope", |v| v.base_safety = "proved".into());
            change("violation scope", |v| v.other_requirements = "holds".into());
            change("violation scope", |v| v.scope = "full".into());
            change("witness shape", |v| v.trace.clear());
            match answer.kind {
                Kind::Loop => {
                    change("loop index", |v| v.back = Some(v.trace.len()));
                    change("foreign trace", |v| {
                        v.trace[0].a[0] = WireValue(serde_json::value::to_raw_value(&99).unwrap());
                    });
                    tested[0] = true;
                }
                Kind::Step => tested[1] = true,
                Kind::Start => tested[2] = true,
                Kind::Path => tested[3] = true,
            }
        }
        assert_eq!(tested, [true; 4]);
        Ok(())
    }
}
