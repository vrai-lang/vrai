//! A single omitted expectation is metadata. Only the original snapshot
//! goes on the wire or into the replay VM. No expectation is graded here.
use crate::{
    Constructor, Delivery, Duty, Failure, Request, STATEMENT, Safe, Scope, Snapshot, Violation,
    WireValue, family, joint, object, objects, plan, route, string_tag,
};
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use spock_syntax::ast::{Item, ModelEntry};
use std::time::Duration;

enum Target<'a> {
    Plain(route::Expectation),
    Time(plan::Plan<'a>),
}

pub(crate) struct Plan<'a> {
    snapshot: &'a Snapshot,
    position: usize,
    target: Target<'a>,
}

pub(crate) fn select(s: &Snapshot) -> Option<Result<Plan<'_>, route::Refusal>> {
    let (_, file) = s.trees.first()?;
    let m = &s.program.model;
    let entries = joint::merged(file, &m.name).ok()?;
    let index = entries
        .iter()
        .position(|e| matches!(e, ModelEntry::Set { key, .. } if key.text == "expect"))?;
    Some(bind(s, index + joint::prefix_len(&s.trees)))
}

fn bind(s: &Snapshot, position: usize) -> Result<Plan<'_>, route::Refusal> {
    use route::Refusal;
    let [(_, file)] = s.trees.as_slice() else { return Err(Refusal::Owner) };
    let p = &s.program;
    let m = &p.model;
    if !m.constraints.is_empty() || !m.step_constraints.is_empty() || !m.step_properties.is_empty()
    {
        return Err(Refusal::Mixed);
    }
    // Structural readers only. Keep inherited replacements at the first
    // occurrence. For time labels lift positions across the one gap below.
    let mut view = file.clone();
    for item in &mut view.items {
        if let Item::Model(model) = item {
            model
                .entries
                .retain(|e| !matches!(e, ModelEntry::Set { key, .. } if key.text == "expect"));
        }
    }
    let target = if m.properties.is_empty() {
        let source = route::select(&view, &m.name)?.bind(p)?;
        if source.version() != route::Version::Plain {
            return Err(Refusal::Mixed);
        }
        Target::Plain(source)
    } else {
        let time = plan::derive(&view, &m.name, p)?;
        if time.family() != plan::Family::Temporal {
            return Err(Refusal::Mixed);
        }
        Target::Time(time)
    };
    Ok(Plan { snapshot: s, position, target })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "snake_case")]
enum StateFinding {
    Safe(usize),
    Violation(#[serde(deserialize_with = "object")] Witness),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    #[serde(deserialize_with = "objects")]
    trace: Vec<Constructor>,
    #[serde(deserialize_with = "string_tag")]
    failure: Failure,
    #[serde(deserialize_with = "Option::deserialize")]
    slot: Option<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StateAnswer {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: String,
    scope: String,
    expect: usize,
    duties: Vec<Duty>,
    #[serde(deserialize_with = "object")]
    finding: StateFinding,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TimeAnswer {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: plan::Family,
    scope: String,
    expect: usize,
    labels: Vec<plan::Label>,
    duties: Vec<Duty>,
    place: plan::Occurrence,
    description: plan::Description,
    finding: family::Finding,
}

fn duties(want: &[route::Duty], got: &[Duty]) -> Result<()> {
    ensure!(got.iter().map(route::Duty::from).eq(want.iter().copied()), "projected duties");
    Ok(())
}

impl Plan<'_> {
    pub(crate) fn version(&self) -> u8 {
        match self.target {
            Target::Plain(_) => 1,
            Target::Time(_) => family::VERSION,
        }
    }

    fn omission(&self, scope: &str, position: usize) -> Result<()> {
        ensure!(scope == "projected", "lost projected scope");
        ensure!(position == self.position, "wrong expect position");
        Ok(())
    }

    pub(crate) fn check(&self, r: &Request<'_>, delivery: &Delivery) -> Result<Box<RawValue>> {
        ensure!(std::ptr::eq(self.snapshot, r.snapshot), "projected snapshot");
        ensure!(r.id()? == r.request_id && self.version() == r.schema_version, "projected binding");
        let raw: WireValue = serde_json::from_slice(&delivery.body)?;
        match &self.target {
            Target::Plain(plan) => {
                let a: StateAnswer = raw.object()?;
                ensure!(
                    a.schema_version == 1
                        && a.statement == STATEMENT
                        && a.request_id == r.request_id
                        && a.model == r.model,
                    "projected identity"
                );
                self.omission(&a.scope, a.expect)?;
                duties(plan.duties(), &a.duties)?;
                // The existing VM probes use Full to select unfiltered
                // transitions. These temporary inputs never become a reply.
                match (a.finding, delivery.status) {
                    (StateFinding::Safe(states), 0) => {
                        Safe { scope: Scope::Full, duties: a.duties, states }.validate(r)?
                    }
                    (StateFinding::Violation(w), 1) => Violation {
                        scope: Scope::Full,
                        duties: a.duties,
                        failure: w.failure,
                        slot: w.slot,
                        trace: w.trace,
                    }
                    .validate(r)?,
                    _ => bail!("projected exit mismatch"),
                }
            }
            Target::Time(plan) => {
                let a: TimeAnswer = raw.object()?;
                ensure!(
                    serde_json::to_value(&a)?
                        == serde_json::from_slice::<serde_json::Value>(&delivery.body)?,
                    "projected time schema"
                );
                ensure!(
                    a.schema_version == family::VERSION
                        && a.statement == plan.family()
                        && a.request_id == r.request_id
                        && a.model == r.model,
                    "projected identity"
                );
                self.omission(&a.scope, a.expect)?;
                duties(plan.duties(), &a.duties)?;
                let lift = |i: usize| i + usize::from(i >= self.position);
                let mut place = plan.place();
                place.position = lift(place.position);
                ensure!(
                    a.place == place && &a.description == plan.description(),
                    "projected property"
                );
                ensure!(
                    a.labels.into_iter().eq(plan.labels().iter().cloned().map(|mut l| {
                        l.position = lift(l.position);
                        l
                    })),
                    "projected labels"
                );
                match (&a.finding, delivery.status) {
                    (family::Finding::Holds, 0) => (),
                    (family::Finding::Loop { slot, path, back }, 1) if *slot == place.index => {
                        family::replay::validate(
                            plan,
                            path,
                            Some(*back),
                            r.limits.max_states.min(r.limits.max_steps),
                        )
                        .map_err(|e| anyhow::anyhow!("projected time replay: {e:?}"))?;
                    }
                    _ => bail!("projected time exit or witness"),
                }
            }
        }
        ensure!(
            r.snapshot.started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
            "projected timeout"
        );
        Ok(raw.0)
    }
}
