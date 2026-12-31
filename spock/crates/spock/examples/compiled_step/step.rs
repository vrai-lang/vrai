//! Version 4 transport and replay. Only validated::Checked can publish.
use crate::{
    Bounded, Delivery, REPLY, REQUEST, Replay, Request, Seen, Snapshot, WireValue, event, route,
    session, string_tag,
};
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde::de::{SeqAccess, Visitor};
use sha2::{Digest, Sha256};
use spock_ir::{Program, Type, Value as IrValue, bitvec::BitVec};
use spock_syntax::ast::{ExprKind, Item, ModelEntry};
use std::collections::HashSet;

const LIMIT: usize = 10_000;

#[derive(Debug, Eq, PartialEq)]
enum Coverage {
    Full,
    Projected(usize),
}

struct Expected {
    coverage: Coverage,
    position: usize,
    rules: Vec<String>,
}

// route::select deliberately reserves expect for another route. Resolve
// this narrower case only for a single-file chain of local assignments.
// A replacement keeps its original position, even an empty invariant list.
fn projected(s: &Snapshot) -> Result<Expected> {
    let [(_, ast)] = s.trees.as_slice() else { bail!("projected imports") };
    let mut name = Some(s.program.model.name.as_str());
    let mut chain = Vec::new();
    let mut seen = HashSet::new();
    while let Some(next) = name {
        ensure!(seen.insert(next), "model cycle");
        let mut matches = ast.items.iter().filter_map(|item| match item {
            Item::Model(m) if m.name.text == next => Some(m),
            _ => None,
        });
        let model = matches.next().context("missing model")?;
        ensure!(matches.next().is_none(), "duplicate model");
        chain.push(model);
        name = model.base.as_ref().map(|n| n.text.as_str());
    }
    let mut slots: Vec<&ModelEntry> = Vec::new();
    let mut positions = std::collections::HashMap::<(bool, &str), usize>::new();
    for model in chain.into_iter().rev() {
        let mut own = HashSet::new();
        for e in &model.entries {
            let key = match e {
                ModelEntry::Set { key, .. } => (false, key.text.as_str()),
                ModelEntry::Const { name, .. } => (true, name.text.as_str()),
                _ => bail!("unsupported projected declaration"),
            };
            ensure!(own.insert(key), "duplicate setting");
            if let Some(&index) = positions.get(&key) {
                *slots.get_mut(index).context("missing setting")? = e;
            } else {
                positions.insert(key, slots.len());
                slots.push(e);
            }
        }
    }
    let mut expect = None;
    let mut listing = None;
    let mut rules = Vec::new();
    let state = s.program.types.get(s.program.state.index()).context("state type")?;
    for (index, entry) in slots.into_iter().enumerate() {
        let ModelEntry::Set { key, value, .. } = entry else { continue };
        match key.text.as_str() {
            "init" | "next" | "deadlock" | "invariants" | "terminal" | "assumptions" => {}
            "expect" => expect = Some(index),
            "step_properties" => {
                listing = Some(index);
                let ExprKind::Seq(xs) = &value.kind else { bail!("step list") };
                for x in xs {
                    let ExprKind::Path(path) = &x.kind else { bail!("step method") };
                    let [owner, method] = path.segments.as_slice() else { bail!("method owner") };
                    ensure!(owner.text == state.name, "foreign method owner");
                    rules.push(method.text.clone());
                }
            }
            _ => bail!("mixed projected scope"),
        }
    }
    Ok(Expected {
        position: listing.context("missing step listing")?,
        coverage: Coverage::Projected(expect.context("missing expect")?),
        rules,
    })
}

fn expected(s: &Snapshot) -> Result<Expected> {
    let p = &s.program;
    let m = &p.model;
    ensure!(
        m.constraints.is_empty()
            && m.step_constraints.is_empty()
            && m.refinements.is_empty()
            && m.properties.is_empty()
            && m.fairness.is_empty()
            && m.hidden.is_empty()
            && !p.probability_model().map_err(anyhow::Error::msg)?,
        "mixed step request"
    );
    let (_, ast) = s.trees.first().context("no step source")?;
    let expectation = route::select(ast, &m.name).and_then(|sel| sel.bind(p));
    let expected = match &expectation {
        Err(route::Refusal::ReservedStep(labels)) => {
            let position = labels.first().context("empty steps")?.position;
            ensure!(
                labels
                    .iter()
                    .all(|x| x.position == position && x.key == route::Listing::StepProperties),
                "step labels"
            );
            Expected {
                position,
                coverage: Coverage::Full,
                rules: labels.iter().map(|x| x.method.clone()).collect(),
            }
        }
        Err(route::Refusal::Omitted(key)) if key == "expect" => projected(s)?,
        Err(route::Refusal::Empty(route::Listing::Invariants)) => projected(s)?,
        _ => bail!("not a step request"),
    };
    ensure!(
        (1..=LIMIT).contains(&expected.rules.len())
            && expected.rules.len() == m.step_properties.len(),
        "wrong rule count"
    );
    let owner = &p.types.get(p.state.index()).context("state type")?.name;
    for (rule, id) in expected.rules.iter().zip(&m.step_properties) {
        let f = p.fns.get(id.index()).context("missing step property")?;
        ensure!(f.name == format!("{owner}::{rule}"), "wrong rule order");
    }
    Ok(expected)
}

/// Immutable capture kept alive for the whole transaction. Version 4
/// binds the exact exported graph (including root) in addition to v1's
/// ordered source digests, model, options and resource limits.
pub(crate) struct Call {
    snapshot: Snapshot,
    expected: Expected,
    id: String,
}

fn id(r: &Request<'_>) -> Result<String> {
    let mut hash = Sha256::new();
    serde_json::to_writer(&mut hash, &(r.id()?, r.graph))?;
    Ok(format!("{:x}", hash.finalize()))
}

fn envelope(s: &Snapshot) -> Result<Request<'_>> {
    let (entry, _) = s.files.first().context("no entry")?;
    ensure!(s.graph.get("entry").and_then(|v| v.as_str()) == Some(entry), "wrong entry");
    let mut r = s.prepare(entry, &s.program.model.name, crate::Selection::Step)?;
    ensure!((1..=30000).contains(&r.limits.timeout_ms), "step timeout");
    r.limits.max_states = r.limits.max_states.min(LIMIT);
    r.limits.max_steps = r.limits.max_steps.min(LIMIT);
    r.request_id = id(&r)?;
    Ok(r)
}

impl Call {
    pub(crate) fn bind(mut snapshot: Snapshot) -> Result<Self> {
        let expected = expected(&snapshot)?;
        // Snapshot::read already lowered this one selection successfully.
        // Never accept a supplied lowering table or bless another model.
        let table = snapshot
            .graph
            .get_mut("lowered")
            .and_then(|v| v.as_object_mut())
            .context("missing lowering table")?;
        ensure!(table.is_empty(), "prepopulated lowering table");
        table.insert(snapshot.program.model.name.clone(), serde_json::Value::Null);
        let id = envelope(&snapshot)?.request_id;
        Ok(Self { snapshot, expected, id })
    }

    pub(crate) fn request(&self) -> Result<Request<'_>> {
        let r = envelope(&self.snapshot)?;
        ensure!(self.id == r.request_id, "snapshot drift");
        Ok(r)
    }

    pub(crate) fn frame(&self) -> Result<Vec<u8>> {
        let r = self.request()?;
        let mut wire = Bounded(vec![0; 4]);
        serde_json::to_writer(&mut wire, &r)?;
        let size = wire.0.len().checked_sub(4).context("short frame")?;
        ensure!(size <= REQUEST, "request too large");
        wire.0
            .get_mut(..4)
            .context("short header")?
            .copy_from_slice(&u32::try_from(size)?.to_be_bytes());
        Ok(wire.0)
    }
}

#[derive(Deserialize, Debug, PartialEq, Eq, Clone, Copy)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Kind {
    Safe,
    State,
    Edge,
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Scope {
    Full,
    Projected,
}

// Do not reserve an attacker-provided length. Read at most LIMIT items,
// with one ignored probe to detect an overlong sequence.
fn bounded<'de, D, T>(d: D) -> Result<Vec<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    struct Items<T>(std::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> Visitor<'de> for Items<T> {
        type Value = Vec<T>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a bounded array")
        }
        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut items = Vec::new();
            while items.len() < LIMIT {
                let Some(item) = seq.next_element()? else { return Ok(items) };
                items.push(item);
            }
            if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                return Err(serde::de::Error::custom("oversized list"));
            }
            Ok(items)
        }
    }
    d.deserialize_seq(Items(std::marker::PhantomData))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    schema_version: u8,
    statement: String,
    request_id: String,
    model: String,
    #[serde(deserialize_with = "string_tag")]
    scope: Scope,
    #[serde(deserialize_with = "Option::deserialize")]
    expect: Option<usize>,
    position: usize,
    #[serde(deserialize_with = "bounded")]
    rules: Vec<String>,
    #[serde(deserialize_with = "string_tag")]
    kind: Kind,
    answer: WireValue,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Cover {
    states: usize,
    edges: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Failure {
    slot: usize,
    #[serde(deserialize_with = "bounded")]
    trace: Vec<WireValue>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct State {
    k: u32,
    #[serde(deserialize_with = "bounded")]
    a: Vec<WireValue>,
}

impl State {
    fn fields(self, p: &Program) -> Result<Vec<IrValue>> {
        ensure!(self.k == 0, "state constructor");
        let fields = p.state_fields();
        ensure!(self.a.len() == fields.len(), "wrong trace arity");
        self.a
            .iter()
            .zip(fields)
            .map(|(raw, field)| {
                // V11 represents a fixed-width field by its mathematical integer.
                // Preserve all 64 bits through RawValue, including unsigned values
                // above i64::MAX. Never narrow a value to make a trace match.
                if let Some(Type::BitVec(ty)) = p.tys.get(field.ty.index()) {
                    let token = raw.0.get();
                    ensure!(token.len() <= 20, "machine integer length");
                    let value = token.parse::<i128>().context("machine integer")?;
                    ensure!(value.to_string() == token, "noncanonical machine integer");
                    Ok(IrValue::BitVec(
                        BitVec::from_int(*ty, value).context("machine integer range")?,
                    ))
                } else {
                    raw.decode(p, field.ty)
                }
            })
            .collect()
    }
}

impl Failure {
    fn replay(self, r: &Request<'_>, kind: Kind) -> Result<()> {
        let p = &r.snapshot.program;
        let n = self.trace.len();
        ensure!(
            n > usize::from(kind == Kind::Edge)
                && n <= r.limits.max_states
                && n - 1 <= r.limits.max_steps,
            "invalid trace length"
        );
        let mut events = Vec::with_capacity(n);
        for (i, raw) in self.trace.iter().enumerate() {
            let args = raw.object::<State>()?.fields(p)?;
            events.push(event(i, Seen::Fields(args.into_iter().map(Seen::Is).collect()))?);
        }
        let report = session(r)?.validate(&spock_ir::Trace { events, ..Default::default() });
        let behavior = report.outcome.behavior();
        match (&report.outcome, kind) {
            (Replay::Diverges { at: 0, .. }, _) => bail!("foreign start"),
            (Replay::Diverges { .. }, _) => bail!("foreign edge"),
            (Replay::Matches { .. }, _) => bail!("rule did not fail"),
            (Replay::PropertyViolated { at, name, .. }, Kind::Edge)
            | (Replay::InvariantViolated { at, name, .. }, Kind::State) => {
                ensure!(*at == n - 1 && behavior.len() == n, "failure endpoint");
                ensure!(
                    behavior.iter().enumerate().all(|(i, m)| {
                        m.event == Some(i) && m.state.action.is_some() == (i != 0)
                    }),
                    "unrecorded step"
                );
                let (ids, offset) = if kind == Kind::Edge {
                    (&p.model.step_properties, 0)
                } else {
                    let mut range = false;
                    for field in p.state_fields() {
                        p.ty_consts(field.ty, &mut |_| range = true);
                    }
                    (&p.model.invariants, usize::from(range))
                };
                let index = ids
                    .iter()
                    .position(|id| p.fns.get(id.index()).is_some_and(|f| f.name == *name))
                    .context("unknown failed rule")?;
                ensure!(self.slot == index + offset, "wrong failure slot");
            }
            _ => bail!("unconfirmed failure"),
        }
        Ok(())
    }
}

pub(crate) struct Checked<'a> {
    kind: Kind,
    call: &'a Call,
    delivery: &'a Delivery,
}

impl Checked<'_> {
    pub(crate) fn kind(&self) -> Kind {
        self.kind
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.delivery.body
    }

    pub(crate) fn projected(&self) -> bool {
        matches!(self.call.expected.coverage, Coverage::Projected(_))
    }
}

impl Delivery {
    pub(crate) fn verify_step<'a>(&'a self, call: &'a Call) -> Result<Checked<'a>> {
        let r = call.request()?;
        ensure!(self.body.len() <= REPLY, "reply too large");
        ensure!(self.body.first() == Some(&b'{') && self.body.last() == Some(&b'}'), "reply frame");
        let o: Reply = serde_json::from_slice(&self.body)?;
        ensure!(o.schema_version == 4 && o.statement == "StepStatementV11.Claim", "step schema");
        ensure!(o.request_id == r.request_id && o.model == r.model, "step request");
        let coverage = match (o.scope, o.expect) {
            (Scope::Full, None) => Coverage::Full,
            (Scope::Projected, Some(i)) => Coverage::Projected(i),
            _ => bail!("scope shape"),
        };
        ensure!(coverage == call.expected.coverage, "wrong scope");
        ensure!(
            o.position == call.expected.position && o.rules == call.expected.rules,
            "step listing"
        );
        match o.kind {
            Kind::Safe => {
                ensure!(coverage == Coverage::Full, "projected safety");
                ensure!(self.status == 0, "wrong exit");
                let cover: Cover = o.answer.object()?;
                ensure!(
                    (1..=r.limits.max_states).contains(&cover.states)
                        && cover.edges <= r.limits.max_steps,
                    "cover limits"
                );
                // Closure and the raw successor rows were checked in Lean.
                // Recheck initial behavior just as the plain route does.
                let mut vm = session(&r)?;
                for i in 0..2 {
                    let count = vm
                        .push(&event(i, Seen::Unknown)?)
                        .map_err(|_| anyhow::anyhow!("initial contradiction"))?;
                    ensure!(
                        (1..=cover.states).contains(&count),
                        "cover smaller than initial behavior"
                    );
                }
            }
            Kind::State | Kind::Edge => {
                ensure!(self.status == 1, "wrong exit");
                o.answer.object::<Failure>()?.replay(&r, o.kind)?;
            }
        }
        Ok(Checked { kind: o.kind, call, delivery: self })
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
