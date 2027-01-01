//! Replay is a second check on the concrete observations. Only the pinned
//! checker can establish fairness, liveness, history or a closed graph.
use crate::plan::{Family, Plan};
use crate::{State, collections};
use serde::Serialize;
use spock_engine::{Backend, trace};
use spock_ir::{Event, Program, Seen, Trace};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Label {
    /// Rust saw the finite failure and every Next edge including closure, with no fairness or deadlock duty.
    ReplayedCompletely,
    /// Rust checked Init and moves including stutters. Lean owns cleanliness, fairness and the property.
    StepsReplayedFairnessAndPropertyByProvedChecker,
    /// Rust checked the start and any supplied Next path. Lean owns the closed graph and branch result.
    ClosedGraphByProvedChecker,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Empty,
    Limit,
    State,
    LateStart,
    MissingStep(usize),
    WrongReturnIndex,
    OpenLoop,
    Property,
    Engine,
}

fn event(p: &Program, i: usize, s: &State) -> Result<Event, Error> {
    let fields = p.state_fields();
    if s.k != 0 || s.a.len() != fields.len() {
        return Err(Error::State);
    }
    let limits = collections::Limits { depth: 127, bytes: crate::MAX_BYTES };
    let values =
        s.a.iter()
            .zip(fields)
            .map(|(v, f)| {
                let raw = serde_json::to_string(v).map_err(|_| Error::State)?;
                collections::decode(p, f.ty, &raw, limits, &collections::rational)
                    .map(Seen::Is)
                    .map_err(|_| Error::State)
            })
            .collect::<Result<_, _>>()?;
    Ok(Event {
        line: u32::try_from(i + 1).map_err(|_| Error::Limit)?,
        state: Seen::Fields(values),
        action: None,
        derived: Seen::Unknown,
        stutter: false,
        ops: None,
    })
}

// A branch path follows Next, never the implicit stutter allowed by
// trace matching. Each complete observation leaves a single visible state
// (the plan excludes hiding). On repeats the VM prefers an implicit stutter,
// so check for an actual self-edge in that exact frontier before advancing.
fn branch_path(p: &Program, events: &[Event], options: &trace::Options) -> Result<Label, Error> {
    let mut vm = trace::Session::open_on(p, options, Backend::Vm).map_err(|_| Error::Engine)?;
    let mut previous = None;
    for (i, event) in events.iter().enumerate() {
        if previous == Some(&event.state) {
            let steps = vm.enabled_steps(options.max_states).map_err(|_| Error::Engine)?;
            let capped = steps.len() == options.max_states;
            if !steps.into_iter().any(|step| {
                Seen::Fields(step.next_state.fields.into_iter().map(Seen::Is).collect())
                    == event.state
            }) {
                return Err(if capped { Error::Limit } else { Error::MissingStep(i) });
            }
        }
        match vm.push(event) {
            Ok(1) => previous = Some(&event.state),
            Err(report) if matches!(report.outcome, trace::Outcome::Diverges { .. }) => {
                return Err(if i == 0 { Error::LateStart } else { Error::MissingStep(i) });
            }
            _ => return Err(Error::Engine),
        }
    }
    Ok(Label::ClosedGraphByProvedChecker)
}

pub(crate) fn validate(
    plan: &Plan<'_>,
    states: &[State],
    back: Option<usize>,
    limit: usize,
) -> Result<Label, Error> {
    if states.is_empty() {
        return Err(Error::Empty);
    }
    if states.len() > limit {
        return Err(Error::Limit);
    }
    let p = plan.program;
    let mut events =
        states.iter().enumerate().map(|(i, s)| event(p, i, s)).collect::<Result<Vec<_>, _>>()?;
    // A history monitor can observe adjacent equal states. Preserve
    // their positions and ask validate for an exact stutter (F0004).
    // Branch paths, in contrast, follow Next edges.
    if back.is_some() {
        // Field order in a constructor object and JSON whitespace are
        // immaterial. Compare decoded observations, never raw tokens.
        let mut previous = None;
        for event in &mut events {
            event.stutter = previous == Some(&event.state);
            previous = Some(&event.state);
        }
    }
    if let Some(to) = back {
        let target = states.get(to).ok_or(Error::WrongReturnIndex)?;
        // V11Temporal.Loop.ending: a one-state cycle names the final state
        // itself. No Next edge is required for this infinite stutter.
        if to != states.len() - 1 {
            let mut closing = event(p, states.len(), target)?;
            closing.stutter = events.last().is_some_and(|last| last.state == closing.state);
            events.push(closing);
        }
    }
    let trace = Trace { events, ..Trace::default() };
    let options = trace::Options { max_states: limit };
    // Never let an early property failure mask a later illegal edge.
    // Keep Init, Next, assumptions and the state's exact observation intact.
    let mut projection = p.clone();
    projection.model.properties.clear();
    if plan.family() == Family::Branch {
        return branch_path(&projection, &trace.events, &options);
    }
    let miss = |at| match at {
        0 => Error::LateStart,
        n if n == states.len() => Error::OpenLoop,
        n => Error::MissingStep(n),
    };
    match spock_engine::validate_on(&projection, &trace, &options, Backend::Vm).outcome {
        trace::Outcome::Matches { behavior } if behavior.len() == trace.events.len() => {
            for (i, m) in behavior.iter().enumerate() {
                let expected = trace.events.get(i).ok_or(Error::Engine)?;
                if m.event != Some(i) || (i > 0 && m.state.action.is_none() != expected.stutter) {
                    return Err(miss(i));
                }
            }
        }
        trace::Outcome::Diverges { at, .. } => return Err(miss(at)),
        _ => return Err(Error::Engine),
    }
    if plan.family() == Family::Past {
        return Ok(Label::StepsReplayedFairnessAndPropertyByProvedChecker);
    }
    let [q] = p.model.properties.as_slice() else { return Err(Error::Property) };
    match spock_engine::validate_on(p, &trace, &options, Backend::Vm).outcome {
        trace::Outcome::PropertyViolated { name, .. }
        | trace::Outcome::InvariantViolated { name, .. }
            if name == q.name =>
        {
            // A finite failure alone settles neither fairness nor cleanliness.
            // Only a full cycle of actual Next steps visits every source,
            // including the last. validate_on does not check deadlock.
            if p.model.fairness.is_empty()
                && !p.model.deadlock
                && trace.events.len() > states.len()
                && !trace.events.iter().any(|event| event.stutter)
            {
                Ok(Label::ReplayedCompletely)
            } else {
                Ok(Label::StepsReplayedFairnessAndPropertyByProvedChecker)
            }
        }
        trace::Outcome::Matches { .. } if !trace::unchecked(p).is_empty() => {
            Ok(Label::StepsReplayedFairnessAndPropertyByProvedChecker)
        }
        trace::Outcome::Matches { .. } => Err(Error::Property),
        _ => Err(Error::Engine),
    }
}
