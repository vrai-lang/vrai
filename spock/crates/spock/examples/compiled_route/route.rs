//! Structural expectations only. The caller supplies the captured entry AST
//! and the Program lowered against that same frozen import graph. This module
//! has no file access, search, fallback or authority to produce a verdict.
use spock_ir::{FnId, Program};
use spock_syntax::ast::{Expr, ExprKind, File, FnItem, FnKind, Item, ModelEntry, SelfMode};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Listing {
    Assumptions,
    Invariants,
    Constraints,
    StepConstraints,
    StepProperties,
    Terminal,
}

/// Positions refer to the merged model, not a lowered predicate array.
/// Repeated labels are distinct occurrences by their order in the vector.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Label {
    pub key: Listing,
    pub position: usize,
    pub method: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Scope {
    Full,
    FullConstrained(Vec<Label>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Duty {
    Step,
    Range,
    Invariant(usize),
    Terminal(usize),
    Deadlock,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Version {
    Plain = 1,
    Filtered = 2,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Model,
    Lowering,
    Duplicate,
    Cycle,
    Pending,
    UnknownSpec,
    ImportedSpec,
    ConflictingSpec,
    SpecSettings,
    LinkedFilters,
    Omitted(String),
    Unknown(String),
    Empty(Listing),
    Shape,
    Mixed,
    Owner,
    Endpoint,
    Lowered(Listing),
    Deadlock,
    ReservedStep(Vec<Label>),
    Version,
    RequestId,
    Statement,
    Scope,
    Length,
    Order,
    Position,
    Method,
    StaleInherited,
    Duties,
}

#[derive(Debug)]
pub struct Expectation {
    model: String,
    scope: Scope,
    duties: Vec<Duty>,
    replaced: Vec<Label>,
}

/// Projection of an already strictly decoded envelope. Framing, result
/// payload, exit and EOF remain the delivery owner's responsibility.
pub struct Envelope<'a> {
    pub version: u8,
    pub request_id: &'a str,
    pub model: &'a str,
    pub statement: &'a str,
    pub scope: &'a Scope,
    pub duties: &'a [Duty],
}

impl Expectation {
    pub fn version(&self) -> Version {
        match self.scope {
            Scope::Full => Version::Plain,
            Scope::FullConstrained(_) => Version::Filtered,
        }
    }

    pub fn scope(&self) -> &Scope {
        &self.scope
    }

    pub fn duties(&self) -> &[Duty] {
        &self.duties
    }

    /// The caller computes the request ID from the frozen snapshot using
    /// version(). Even a self-consistent ID cannot override that version.
    pub fn compare(&self, request_id: &str, reply: &Envelope<'_>) -> Result<(), Refusal> {
        if reply.version != self.version() as u8 {
            return Err(Refusal::Version);
        }
        if request_id.is_empty() || reply.request_id != request_id {
            return Err(Refusal::RequestId);
        }
        if reply.model != self.model {
            return Err(Refusal::Model);
        }
        if reply.statement != "SourceStatementV11.Claim" {
            return Err(Refusal::Statement);
        }
        if reply.duties != self.duties {
            return Err(Refusal::Duties);
        }
        match (&self.scope, reply.scope) {
            (Scope::Full, Scope::Full) => Ok(()),
            (Scope::FullConstrained(expected), Scope::FullConstrained(actual)) => {
                if actual.len() != expected.len() {
                    return Err(Refusal::Length);
                }
                for (want, got) in expected.iter().zip(actual) {
                    if want == got {
                        continue;
                    }
                    // Classify the first mismatch without treating a duplicated
                    // method as a permutation of the expected occurrences.
                    if !expected.iter().any(|l| l.key == got.key && l.position == got.position) {
                        return Err(Refusal::Position);
                    }
                    let count = |labels: &[Label]| labels.iter().filter(|l| *l == got).count();
                    return Err(if count(expected) == count(actual) {
                        Refusal::Order
                    } else if self.replaced.contains(got) && !expected.contains(got) {
                        Refusal::StaleInherited
                    } else {
                        Refusal::Method
                    });
                }
                Ok(())
            }
            (Scope::Full, Scope::FullConstrained(_)) | (Scope::FullConstrained(_), Scope::Full) => {
                Err(Refusal::Scope)
            }
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Key<'a> {
    Atoms(&'a str),
    Type(String),
    Const(&'a str),
    Set(&'a str),
    Spec,
    Refines,
}

fn key(entry: &ModelEntry) -> Key<'_> {
    match entry {
        ModelEntry::Atoms { ty, .. } => Key::Atoms(&ty.text),
        ModelEntry::Type { ty, .. } => Key::Type(ty.text()),
        ModelEntry::Const { name, .. } => Key::Const(&name.text),
        ModelEntry::Set { key, .. } => Key::Set(&key.text),
        ModelEntry::Spec { .. } => Key::Spec,
        ModelEntry::Refines { .. } => Key::Refines,
    }
}

struct Slot<'a> {
    entry: &'a ModelEntry,
    prior: Vec<&'a ModelEntry>,
}

// Mirror resolve_model, including compaction *before* replacements. An
// overridden listing (even an empty one) no longer contributes obligations.
fn resolve<'a>(file: &'a File, model: &str) -> Result<Vec<Slot<'a>>, Refusal> {
    let mut models = HashMap::new();
    for item in &file.items {
        if let Item::Model(m) = item
            && models.insert(m.name.text.as_str(), m).is_some()
        {
            return Err(Refusal::Duplicate);
        }
    }
    let mut chain = Vec::new();
    let mut seen = HashSet::new();
    let mut next = Some(model);
    while let Some(name) = next {
        if !seen.insert(name) {
            return Err(Refusal::Cycle);
        }
        let m = models.get(name).ok_or(Refusal::Model)?;
        chain.push(*m);
        next = m.base.as_ref().map(|b| b.text.as_str());
    }
    let mut slots: Vec<Slot<'_>> = Vec::new();
    let mut positions: HashMap<Key<'_>, usize> = HashMap::new();
    for m in chain.into_iter().rev() {
        let own: HashSet<_> = m.entries.iter().map(key).collect();
        if own.len() != m.entries.len() {
            return Err(Refusal::Duplicate);
        }
        if own.contains(&Key::Spec) {
            slots.retain(|s| {
                let k = key(s.entry);
                !matches!(k, Key::Set("init" | "next" | "fairness")) || own.contains(&k)
            });
            positions.clear();
            positions.extend(slots.iter().enumerate().map(|(i, s)| (key(s.entry), i)));
        }
        for entry in &m.entries {
            if let Some(&i) = positions.get(&key(entry)) {
                let slot = slots.get_mut(i).ok_or(Refusal::Shape)?;
                slot.prior.push(slot.entry);
                slot.entry = entry;
            } else {
                positions.insert(key(entry), slots.len());
                slots.push(Slot { entry, prior: Vec::new() });
            }
        }
    }
    Ok(slots)
}

// Expand only the surviving spec, after inherited entries have been
// compacted and replaced. Moving its actions to the front would change
// filter labels on either side of the spec (V11Link.resolve).
fn expand_spec<'a>(file: &'a File, slots: &mut Vec<Slot<'a>>) -> Result<bool, Refusal> {
    let Some((index, path)) = slots.iter().enumerate().find_map(|(i, slot)| match slot.entry {
        ModelEntry::Spec { spec, .. } => Some((i, spec)),
        _ => None,
    }) else {
        return Ok(false);
    };
    if slots.iter().any(|s| matches!(key(s.entry), Key::Set("init" | "next" | "fairness"))) {
        return Err(Refusal::ConflictingSpec);
    }
    let [name] = path.segments.as_slice() else { return Err(Refusal::ImportedSpec) };
    let mut local = file.items.iter().filter_map(|item| match item {
        Item::Spec(s) if s.name.text == name.text => Some(s),
        _ => None,
    });
    let Some(spec) = local.next() else {
        return Err(if file.items.iter().any(|item| matches!(item, Item::Use(_))) {
            Refusal::ImportedSpec
        } else {
            Refusal::UnknownSpec
        });
    };
    if local.next().is_some() {
        return Err(Refusal::Duplicate);
    }
    let keys: HashSet<_> = spec.entries.iter().map(key).collect();
    if keys.contains(&Key::Set("fairness")) {
        return Err(Refusal::Omitted("fairness".into()));
    }
    if spec.entries.len() != 2
        || !keys.contains(&Key::Set("init"))
        || !keys.contains(&Key::Set("next"))
    {
        return Err(Refusal::SpecSettings);
    }
    slots.splice(index..=index, spec.entries.iter().map(|entry| Slot { entry, prior: Vec::new() }));
    Ok(true)
}

fn items(value: &Expr) -> &[Expr] {
    match &value.kind {
        ExprKind::Seq(xs) => xs,
        _ => std::slice::from_ref(value),
    }
}

fn member(value: &Expr) -> Result<(&str, &str), Refusal> {
    let ExprKind::Path(p) = &value.kind else { return Err(Refusal::Shape) };
    let [owner, name] = p.segments.as_slice() else { return Err(Refusal::Owner) };
    Ok((&owner.text, &name.text))
}

pub struct Selection<'a> {
    expanded: bool,
    methods: HashMap<&'a str, &'a FnItem>,
    model: &'a str,
    owner: &'a str,
    init: &'a str,
    next: &'a str,
    labels: Vec<Label>,
    replaced: Vec<Label>,
    deadlock: bool,
}

pub fn select<'a>(file: &'a File, model: &'a str) -> Result<Selection<'a>, Refusal> {
    let mut slots = resolve(file, model)?;
    let expanded = expand_spec(file, &mut slots)?;
    // With a local spec the linker prepends each initialized constant.
    // Imported bindings cannot be counted from this file alone.
    let prefix = if expanded {
        file.items.iter().filter(|item| matches!(item, Item::Const(c) if c.value.is_some())).count()
    } else {
        0
    };
    let mut init = None;
    let mut next = None;
    let mut settings = Vec::new();
    for (position, slot) in slots.iter().enumerate() {
        match slot.entry {
            ModelEntry::Atoms { .. } | ModelEntry::Const { .. } => continue,
            ModelEntry::Type { .. } => return Err(Refusal::Omitted("type".into())),
            ModelEntry::Refines { .. } => return Err(Refusal::Pending),
            ModelEntry::Spec { .. } => return Err(Refusal::SpecSettings),
            ModelEntry::Set { key, value, .. } if key.text == "init" => init = Some(value),
            ModelEntry::Set { key, value, .. } if key.text == "next" => next = Some(value),
            ModelEntry::Set { key, value, .. } => {
                settings.push((prefix + position, key, value, &slot.prior));
            }
        }
    }
    let (owner, init) = member(init.ok_or(Refusal::Endpoint)?)?;
    let (other, next) = member(next.ok_or(Refusal::Endpoint)?)?;
    if owner != other {
        return Err(Refusal::Owner);
    }
    let mut labels = Vec::new();
    let mut replaced = Vec::new();
    let mut deadlock = true;
    for (position, key, value, prior) in settings {
        let kind = match key.text.as_str() {
            "deadlock" => {
                let ExprKind::Bool(b) = value.kind else { return Err(Refusal::Shape) };
                deadlock = b;
                continue;
            }
            "assumptions" => Listing::Assumptions,
            "invariants" => Listing::Invariants,
            "constraints" => Listing::Constraints,
            "step_constraints" => Listing::StepConstraints,
            "step_properties" => Listing::StepProperties,
            "terminal" => Listing::Terminal,
            "properties" | "expect" | "fairness" | "symmetry" | "view" | "rankings"
            | "inductive" | "covers" | "hidden" | "inputs" | "environment" | "log" => {
                return Err(Refusal::Omitted(key.text.clone()));
            }
            _ => return Err(Refusal::Unknown(key.text.clone())),
        };
        let list = items(value);
        if list.is_empty() {
            return Err(Refusal::Empty(kind));
        }
        if kind == Listing::Terminal && !matches!(value.kind, ExprKind::Path(_)) {
            return Err(Refusal::Shape);
        }
        let label = |name: &str| Label { key: kind, position, method: name.to_owned() };
        for x in list {
            let name = if kind == Listing::Assumptions {
                let ExprKind::Path(p) = &x.kind else { return Err(Refusal::Shape) };
                let [name] = p.segments.as_slice() else { return Err(Refusal::Shape) };
                &name.text
            } else {
                let (o, name) = member(x)?;
                if o != owner {
                    return Err(Refusal::Owner);
                }
                name
            };
            labels.push(label(name));
        }
        // Diagnostics only. Old entries neither supply nor validate a label.
        for old in prior {
            if let ModelEntry::Set { value, .. } = old {
                for x in items(value) {
                    if let Ok((_, name)) = member(x) {
                        replaced.push(label(name));
                    }
                }
            }
        }
    }
    if !deadlock && labels.iter().any(|l| l.key == Listing::Terminal) {
        return Err(Refusal::Deadlock);
    }
    // Retain the linked-filter guard outside the checked local expansion.
    if labels.iter().any(|l| matches!(l.key, Listing::Constraints | Listing::StepConstraints))
        && file.items.iter().any(|item| {
            matches!(item, Item::Use(_)) || (!expanded && matches!(item, Item::Spec(_)))
        })
    {
        return Err(Refusal::LinkedFilters);
    }
    // Index local inherent declarations once, even for repeated labels.
    let mut methods = HashMap::new();
    for item in &file.items {
        if let Item::Impl(i) = item
            && i.trait_path.is_none()
            && i.ty.text == owner
            && i.ty_args.is_empty()
            && i.type_params.is_empty()
        {
            for d in &i.items {
                if methods.insert(d.name.text.as_str(), d).is_some() {
                    return Err(Refusal::Duplicate);
                }
            }
        }
    }
    Ok(Selection { expanded, methods, model, owner, init, next, labels, replaced, deadlock })
}

impl Selection<'_> {
    fn group(&self, p: &Program, source: u32, key: Listing, ids: &[FnId]) -> Result<(), Refusal> {
        let mut actual = ids.iter();
        for label in self.labels.iter().filter(|l| l.key == key) {
            let f =
                actual.next().and_then(|id| p.fns.get(id.index())).ok_or(Refusal::Lowered(key))?;
            if key == Listing::Assumptions {
                if f.name != label.method {
                    return Err(Refusal::Lowered(key));
                }
                continue;
            }
            let Some((owner, name)) = f.name.rsplit_once("::") else { return Err(Refusal::Owner) };
            if owner != self.owner || f.span.file != source {
                return Err(Refusal::Owner);
            }
            if name != label.method {
                return Err(Refusal::Lowered(key));
            }
            if matches!(
                key,
                Listing::Constraints | Listing::StepConstraints | Listing::StepProperties
            ) {
                // Lowering also accepts static functions with explicit state
                // arguments. Filter/step labels require an inherent method.
                let d = self.methods.get(name).ok_or(Refusal::Owner)?;
                if d.span.lo != f.span.lo
                    || d.span.hi != f.span.hi
                    || d.is_spec
                    || d.self_param.map(|s| s.mode) != Some(SelfMode::Move)
                    || !d.type_params.is_empty()
                    || d.params.len() != usize::from(key != Listing::Constraints)
                    || !matches!(p.tys.get(f.ret.index()), Some(spock_ir::Type::Bool))
                {
                    return Err(Refusal::Lowered(key));
                }
            }
        }
        if actual.next().is_some() {
            return Err(Refusal::Lowered(key));
        }
        Ok(())
    }

    /// Bind once before framing. Only a nonempty filter list selects v2.
    /// Step-only requests stay reserved until their delivery is connected.
    pub fn bind(self, p: &Program) -> Result<Expectation, Refusal> {
        self.bind_in(p, None)
    }

    // V10 supplies the file of the resolved state declaration. Earlier
    // versions still require the local owner and reject linked filters.
    pub(crate) fn bind_in(
        self,
        p: &Program,
        linked_owner: Option<u32>,
    ) -> Result<Expectation, Refusal> {
        let source = linked_owner.unwrap_or(0);
        let m = &p.model;
        if m.name != self.model {
            return Err(Refusal::Model);
        }
        if p.has_ops() || !p.traits.is_empty() || !p.opaque_fields.is_empty() {
            return Err(Refusal::Omitted("type".into()));
        }
        if !m.refinements.is_empty() {
            return Err(Refusal::Pending);
        }
        if !m.hidden.is_empty()
            || m.inputs.is_some()
            || m.environment.is_some()
            || m.log.is_some()
            || m.assumptions_only
            || !m.covers.is_empty()
            || !m.inductive.is_empty()
            || !m.properties.is_empty()
            || !m.fairness.is_empty()
            || !m.symmetry.is_empty()
            || m.view.is_some()
            || !m.rankings.is_empty()
            || !m.closure.is_empty()
        {
            return Err(Refusal::Mixed);
        }
        if m.deadlock != self.deadlock || (!m.deadlock && m.terminal.is_some()) {
            return Err(Refusal::Deadlock);
        }
        let state = p.types.get(p.state.index()).ok_or(Refusal::Owner)?;
        if state.name != self.owner || state.span.file != source {
            return Err(Refusal::Owner);
        }
        for (id, name) in [(m.init, self.init), (m.next, self.next)] {
            let action = p.actions.get(id.index()).ok_or(Refusal::Endpoint)?;
            if action.span.file != source || action.name != format!("{}::{name}", self.owner) {
                return Err(Refusal::Endpoint);
            }
            if self.expanded || linked_owner.is_some() {
                let decl = self.methods.get(name).ok_or(Refusal::Endpoint)?;
                if decl.kind != FnKind::Action
                    || decl.span.lo != action.span.lo
                    || decl.span.hi != action.span.hi
                {
                    return Err(Refusal::Endpoint);
                }
            }
        }
        self.group(p, source, Listing::Assumptions, &m.assumptions)?;
        self.group(p, source, Listing::Invariants, &m.invariants)?;
        self.group(p, source, Listing::Terminal, m.terminal.as_slice())?;
        self.group(p, source, Listing::Constraints, &m.constraints)?;
        self.group(p, source, Listing::StepConstraints, &m.step_constraints)?;
        self.group(p, source, Listing::StepProperties, &m.step_properties)?;

        let mut filters = Vec::new();
        let mut steps = Vec::new();
        for label in self.labels {
            match label.key {
                Listing::Constraints | Listing::StepConstraints => filters.push(label),
                Listing::StepProperties => steps.push(label),
                Listing::Assumptions | Listing::Invariants | Listing::Terminal => {}
            }
        }
        if !steps.is_empty() {
            return Err(if filters.is_empty() {
                Refusal::ReservedStep(steps)
            } else {
                Refusal::Mixed
            });
        }
        let scope = if filters.is_empty() { Scope::Full } else { Scope::FullConstrained(filters) };
        Ok(Expectation {
            model: self.model.to_owned(),
            scope,
            duties: duties(p),
            replaced: self.replaced,
        })
    }
}

// Like v1, positions in the physical predicate array exclude Step but
// include a possible range predicate. They are not model-entry positions.
fn duties(p: &Program) -> Vec<Duty> {
    let mut result = vec![Duty::Step];
    let mut bounded = false;
    for field in p.state_fields() {
        p.ty_consts(field.ty, &mut |_| bounded = true);
    }
    if bounded {
        result.push(Duty::Range);
    }
    for _ in &p.model.invariants {
        result.push(Duty::Invariant(result.len() - 1));
    }
    if p.model.terminal.is_some() {
        result.push(Duty::Terminal(result.len() - 1));
    }
    if p.model.deadlock {
        result.push(Duty::Deadlock);
    }
    result
}
