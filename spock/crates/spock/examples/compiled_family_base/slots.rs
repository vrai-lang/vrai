//! Extend the single-property partition with the base predicates. Neither
//! structural projection is a program to export, evaluate or certify.
use crate::plan::{self, Description, Family, Label, Occurrence};
use crate::route::{self, Duty, Listing, Refusal, Scope};
use spock_ir::{FnId, Program};
use spock_syntax::ast::{File, FnKind, Item, ModelEntry, SelfMode};
use std::collections::{HashMap, HashSet};

fn safety(k: &str) -> Option<Listing> {
    match k {
        "invariants" => Some(Listing::Invariants),
        "assumptions" => Some(Listing::Assumptions),
        "terminal" => Some(Listing::Terminal),
        _ => None,
    }
}

fn without(file: &File, remove: impl Fn(&str) -> bool) -> File {
    let mut result = file.clone();
    for item in &mut result.items {
        if let Item::Model(m) = item {
            m.entries.retain(|e| !matches!(e, ModelEntry::Set { key, .. } if remove(&key.text)));
        }
    }
    result
}

// The two readers validate replacement values and duplicates. Only the
// FIRST occurrence of each key contributes a position. Valued globals
// follow these entries on the local, unlinked route.
fn positions(file: &File, model: &str) -> Result<Vec<String>, Refusal> {
    let mut models = HashMap::new();
    for item in &file.items {
        if let Item::Model(m) = item
            && models.insert(m.name.text.as_str(), m).is_some()
        {
            return Err(Refusal::Duplicate);
        }
    }
    let mut chain = Vec::new();
    let mut next = Some(model);
    while let Some(name) = next {
        if chain.len() >= models.len() {
            return Err(Refusal::Cycle);
        }
        let m = models.get(name).ok_or(Refusal::Model)?;
        chain.push(*m);
        next = m.base.as_ref().map(|b| b.text.as_str());
    }
    let mut seen = HashSet::new();
    let mut keys = Vec::new();
    for m in chain.into_iter().rev() {
        for e in &m.entries {
            let k = match e {
                ModelEntry::Set { key, .. } => key.text.clone(),
                ModelEntry::Const { name, .. } => format!("const:{}", name.text),
                ModelEntry::Atoms { ty, .. } => format!("atoms:{}", ty.text),
                _ => return Err(Refusal::Mixed),
            };
            if seen.insert(k.clone()) {
                keys.push(k);
            }
        }
    }
    Ok(keys)
}

// v1 has compared each source path to the lowered name in order. Also
// require the actual local declaration: a name alone is not its identity.
fn methods(file: &File, p: &Program, key: Listing) -> Result<Vec<String>, Refusal> {
    let ids: &[FnId] = match key {
        Listing::Assumptions => &p.model.assumptions,
        Listing::Invariants => &p.model.invariants,
        Listing::Terminal => p.model.terminal.as_slice(),
        _ => return Err(Refusal::Mixed),
    };
    let mut names = Vec::new();
    for id in ids {
        let bad = Refusal::Lowered(key);
        let f = p.fns.get(id.index()).ok_or(Refusal::Lowered(key))?;
        let decl = file
            .items
            .iter()
            .find_map(|item| match (item, f.name.rsplit_once("::")) {
                (Item::Fn(d), None) if d.name.text == f.name => Some(d),
                (Item::Impl(i), Some((owner, name)))
                    if i.ty.text == owner
                        && i.ty_args.is_empty()
                        && i.type_params.is_empty()
                        && i.trait_path.is_none() =>
                {
                    i.items.iter().find(|d| d.name.text == name)
                }
                _ => None,
            })
            .ok_or(Refusal::Owner)?;
        let receiver = (key != Listing::Assumptions).then_some(SelfMode::Move);
        if f.span.file != 0
            || f.span.lo != decl.span.lo
            || f.span.hi != decl.span.hi
            || decl.is_spec
            || decl.kind != FnKind::Fn
            || !decl.type_params.is_empty()
            || !decl.params.is_empty()
            || decl.self_param.map(|s| s.mode) != receiver
            || !matches!(p.tys.get(f.ret.index()), Some(spock_ir::Type::Bool))
        {
            return Err(bad);
        }
        names.push(f.name.clone());
    }
    Ok(names)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    pub family: Family,
    pub labels: Vec<Label>,
    pub place: Occurrence,
    pub description: Description,
    pub duties: Vec<Duty>,
}

// Re-index the occurrence in every list, including repeated expansions.
fn lift(
    plan: &plan::Plan<'_>,
    mut labels: Vec<Label>,
    duties: &[Duty],
) -> Result<Binding, Refusal> {
    let mut at = Vec::new();
    for (i, label) in labels.iter_mut().enumerate() {
        if safety(&label.key).is_none() {
            if label.position != at.len() {
                return Err(Refusal::Position);
            }
            at.push(i);
        }
        label.position = i;
    }
    let restore = |x: &mut Occurrence| -> Result<(), Refusal> {
        x.position = *at.get(x.position).ok_or(Refusal::Position)?;
        Ok(())
    };
    let mut place = plan.place();
    restore(&mut place)?;
    let mut description = plan.description().clone();
    if let Description::Behavior { lists } = &mut description {
        for x in lists
            .asked
            .iter_mut()
            .chain(&mut lists.owed)
            .chain(&mut lists.vacant)
            .chain(&mut lists.views)
            .chain(lists.model.iter_mut().map(|m| &mut m.at_))
        {
            restore(x)?;
        }
    }
    Ok(Binding { family: plan.family(), labels, place, description, duties: duties.to_vec() })
}

impl Binding {
    pub fn compare(
        &self,
        family: Family,
        description: &Description,
        place: Occurrence,
        labels: &[Label],
        duties: &[Duty],
    ) -> Result<(), Refusal> {
        if family != self.family || *description != self.description {
            return Err(Refusal::Statement);
        }
        if place != self.place || labels.len() != self.labels.len() {
            return Err(Refusal::Position);
        }
        for (l, r) in labels.iter().zip(&self.labels) {
            if l.position != r.position || l.key != r.key {
                return Err(Refusal::Position);
            }
            if l.methods != r.methods {
                return Err(Refusal::Method);
            }
        }
        if duties != self.duties {
            return Err(Refusal::Duties);
        }
        Ok(())
    }
}

pub fn derive(file: &File, model: &str, p: &Program) -> Result<Binding, Refusal> {
    bind(file, model, p, |binding, _| binding)
}

// Test replay uses the original, unprojected IR. Do not export the
// intermediate plan, whose positions omit the base predicates.
pub(crate) fn bind<T>(
    file: &File,
    model: &str,
    p: &Program,
    consume: impl FnOnce(Binding, &plan::Plan<'_>) -> T,
) -> Result<T, Refusal> {
    let base = without(file, |k| matches!(k, "properties" | "fairness"));
    let mut ir = p.clone();
    ir.model.properties.clear();
    ir.model.fairness.clear();
    let check = route::select(&base, model)?.bind(&ir)?;
    if check.scope() != &Scope::Full {
        return Err(Refusal::Mixed);
    }

    let property = without(file, |k| safety(k).is_some());
    let mut projected = p.clone();
    projected.model.invariants.clear();
    projected.model.assumptions.clear();
    projected.model.terminal = None;
    let mut plan = plan::derive(&property, model, &projected)?;
    let mut labels = plan.labels().to_vec();
    for (position, key) in positions(file, model)?.into_iter().enumerate() {
        if let Some(kind) = safety(&key) {
            if position > labels.len() {
                return Err(Refusal::Position);
            }
            labels.insert(position, Label { key, position, methods: methods(file, p, kind)? });
        } else if labels.get(position).is_none_or(|l| l.key != key) {
            return Err(Refusal::Position);
        }
    }
    let binding = lift(&plan, labels, check.duties())?;
    plan.program = p;
    Ok(consume(binding, &plan))
}
