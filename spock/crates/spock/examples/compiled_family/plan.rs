//! Source-only partition for the four single-property v3 families.
//! The caller supplies the AST and lowering of the same frozen snapshot.
use crate::route::{self, Refusal, Scope};
use serde::{Deserialize, Serialize};
use spock_ir::{Builtin, Domain, ExprKind as Ir, Fairness, Program, Temporal};
use spock_syntax::ast::{Expr, ExprKind, File, Item, ModelEntry};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Family {
    #[serde(rename = "TemporalStatementV11.Claim")]
    Temporal,
    #[serde(rename = "BehaviorStatementV11.Claim")]
    Behavior,
    #[serde(rename = "BranchStatementV11.Claim")]
    Branch,
    #[serde(rename = "PastStatementV11.Claim")]
    Past,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Label {
    pub key: String,
    pub position: usize,
    pub methods: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Occurrence {
    pub position: usize,
    pub index: usize,
}

// V11FairRefine.Instance for literal integer binder domains.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    pub at_: Occurrence,
    pub strong: bool,
    pub names: Vec<String>,
    pub values: Vec<i64>,
}

// Project asked/owed to their occurrences. The statement and snapshot
// bind the selected formula. Keep every expanded model instance in order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expanded {
    pub asked: Vec<Occurrence>,
    pub owed: Vec<Occurrence>,
    pub model: Vec<Instance>,
    pub vacant: Vec<Occurrence>,
    pub views: Vec<Occurrence>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Part {
    Initial,
    Invariant,
    Live,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Past,
    Within(u32),
}

// Past and Branch require the older Temporal reader to have declined
// this exact occurrence. Its internal diagnostic is not a wire field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Earlier {
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Description {
    Temporal { parts: Vec<Part> },
    Behavior { lists: Expanded },
    Branch { asked: Earlier },
    Past { asked: Earlier, kind: Kind },
}

#[derive(Debug)]
pub struct Plan<'a> {
    pub(crate) program: &'a Program,
    base: route::Expectation,
    labels: Vec<Label>,
    place: Occurrence,
    description: Description,
}

impl Plan<'_> {
    pub fn family(&self) -> Family {
        match self.description {
            Description::Temporal { .. } => Family::Temporal,
            Description::Behavior { .. } => Family::Behavior,
            Description::Branch { .. } => Family::Branch,
            Description::Past { .. } => Family::Past,
        }
    }
    pub fn labels(&self) -> &[Label] {
        &self.labels
    }
    pub fn place(&self) -> Occurrence {
        self.place
    }
    pub fn scope(&self) -> &Scope {
        self.base.scope()
    }
    pub fn duties(&self) -> &[route::Duty] {
        self.base.duties()
    }
    pub fn fairness(&self) -> &[Fairness] {
        &self.program.model.fairness
    }
    pub fn description(&self) -> &Description {
        &self.description
    }
}

fn method(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Path(p) => p.text(),
        ExprKind::Call { callee, args } => {
            let ExprKind::Path(p) = &callee.kind else { return String::new() };
            match args.first().map(|a| &a.value.kind) {
                Some(ExprKind::Path(first)) => format!("{}({})", p.text(), first.text()),
                _ => p.text(),
            }
        }
        _ => String::new(),
    }
}

// Replacement preserves the original slot. Keep non-list entries too.
// Linked units and specs can insert bindings before the local entries.
fn slots<'a>(file: &'a File, model: &str) -> Result<Vec<(String, Option<&'a Expr>)>, Refusal> {
    let mut models = HashMap::new();
    // Integrated.modules bypasses ModuleResolve on a single file without
    // use/spec. Models.compose appends valued declarations after the merge.
    let mut constants = Vec::new();
    for item in &file.items {
        match item {
            Item::Use(_) | Item::Spec(_) => return Err(Refusal::SpecSettings),
            Item::Const(c) if c.value.is_some() => {
                constants.push(format!("const:{}", c.name.text));
            }
            Item::Model(m) if models.insert(m.name.text.as_str(), m).is_some() => {
                return Err(Refusal::Duplicate);
            }
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    let mut chain = Vec::new();
    let mut next = Some(model);
    while let Some(name) = next {
        if !seen.insert(name) {
            return Err(Refusal::Cycle);
        }
        let m = models.get(name).ok_or(Refusal::Model)?;
        next = m.base.as_ref().map(|b| b.text.as_str());
        chain.push(*m);
    }
    let mut entries = Vec::new();
    let mut positions = HashMap::new();
    for m in chain.into_iter().rev() {
        let mut own = HashSet::new();
        for entry in &m.entries {
            let (key, value) = match entry {
                ModelEntry::Set { key, value, .. } => (key.text.clone(), Some(value)),
                ModelEntry::Atoms { ty, .. } => (format!("atoms:{}", ty.text), None),
                ModelEntry::Const { name, .. } => (format!("const:{}", name.text), None),
                ModelEntry::Type { .. } | ModelEntry::Spec { .. } => {
                    return Err(Refusal::SpecSettings);
                }
                ModelEntry::Refines { .. } => return Err(Refusal::Pending),
            };
            if !own.insert(key.clone()) {
                return Err(Refusal::Duplicate);
            }
            if let Some(i) = positions.get(&key) {
                *entries.get_mut(*i).ok_or(Refusal::Position)? = (key, value);
            } else {
                positions.insert(key.clone(), entries.len());
                entries.push((key, value));
            }
        }
    }
    for key in constants {
        if positions.insert(key.clone(), entries.len()).is_some() {
            return Err(Refusal::Duplicate);
        }
        entries.push((key, None));
    }
    Ok(entries)
}

// lower.rs lowers bounded leads_to to AG(p => AF[k] q). That same IR
// can be written with explicit branching operators, so recover the source
// operator (also through local zero-argument helpers) before dispatch.
fn deadline<'a>(
    file: &'a File,
    mut e: &'a Expr,
    tree: &spock_ir::BranchFormula,
) -> Result<Option<u32>, Refusal> {
    use spock_ir::{BranchFormula as B, BranchOp as Op};
    let B::Paths(Op::Always(None), inner) = tree else { return Ok(None) };
    let B::Implies(p, af) = inner.as_ref() else { return Ok(None) };
    let B::Paths(Op::Inevitably(Some(k)), q) = af.as_ref() else { return Ok(None) };
    if p.path_ops().next().is_some() || q.path_ops().next().is_some() {
        return Ok(None);
    }
    let mut bound = None;
    let mut seen = HashSet::new();
    loop {
        let path = match &e.kind {
            ExprKind::Path(p) => p,
            ExprKind::Block(b) if b.stmts.is_empty() => {
                e = &b.tail;
                continue;
            }
            ExprKind::Within { changes, body } if body.stmts.is_empty() => {
                bound = Some(*changes);
                e = &body.tail;
                continue;
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::Path(p) = &callee.kind else { return Err(Refusal::Shape) };
                if !args.is_empty() {
                    if p.text() != "leads_to" {
                        return Ok(None);
                    }
                    if bound != Some(*k) || args.len() != 2 || args.iter().any(|a| a.name.is_some())
                    {
                        return Err(Refusal::Shape);
                    }
                    return Ok(bound);
                }
                p
            }
            _ => return Err(Refusal::Shape),
        };
        if !seen.insert(path.text()) {
            return Err(Refusal::Cycle);
        }
        let f = file
            .items
            .iter()
            .find_map(|item| match (item, path.segments.as_slice()) {
                (Item::Fn(f), [n]) if f.name.text == n.text => Some(f),
                (Item::Impl(i), [o, n]) if i.ty.text == o.text && i.trait_path.is_none() => {
                    i.items.iter().find(|f| f.name.text == n.text)
                }
                _ => None,
            })
            .ok_or(Refusal::Owner)?;
        if !f.params.is_empty() || !f.body.stmts.is_empty() {
            return Err(Refusal::Shape);
        }
        e = &f.body.tail;
    }
}

fn linear(root: &Temporal) -> Result<bool, Refusal> {
    use Temporal::*;
    let mut behavior = false;
    let mut work = vec![root];
    while let Some(t) = work.pop() {
        match t {
            Branch(_) | Past(_) | Probability(..) => return Err(Refusal::Mixed),
            Step(..) => behavior = true,
            State(_, args) => behavior |= !args.is_empty(),
            Not(p) | Always(p) | Eventually(p) => work.push(p),
            All(_, _, p) | Any(_, _, p) => {
                behavior = true;
                work.push(p);
            }
            And(ps) | Or(ps) => work.extend(ps),
            Implies(p, q) | LeadsTo(p, q) => {
                work.push(p);
                work.push(q);
            }
        }
    }
    Ok(behavior)
}

// V11Temporal.Form.parts flattens only root conjunctions.
fn parts(root: &Temporal) -> Vec<Part> {
    fn still(t: &Temporal) -> bool {
        match t {
            Temporal::State(..) => true,
            Temporal::Not(p) => still(p),
            Temporal::And(ps) | Temporal::Or(ps) => ps.iter().all(still),
            Temporal::Implies(p, q) => still(p) && still(q),
            _ => false,
        }
    }
    let mut out = Vec::new();
    let mut todo = vec![root];
    while let Some(t) = todo.pop() {
        match t {
            Temporal::And(ps) => todo.extend(ps.iter().rev()),
            Temporal::Always(p) if still(p) => out.push(Part::Invariant),
            q if still(q) => out.push(Part::Initial),
            _ => out.push(Part::Live),
        }
    }
    out
}

// Only literal integer domains have an independent expansion here.
// Decline unfamiliar domains, empty clauses and oversize expansions.
fn instances(
    f: &Fairness,
    at_: Occurrence,
    out: &mut Vec<Instance>,
    budget: &mut usize,
) -> Result<(), Refusal> {
    let mut count = 1usize;
    let mut names = Vec::new();
    let mut domains = Vec::new();
    for (id, d) in &f.binders {
        names.push(f.locals.get(id.index()).ok_or(Refusal::Shape)?.name.clone());
        let Domain::Set(e) = d else { return Err(Refusal::Shape) };
        let Ir::Builtin(op, args) = &e.kind else { return Err(Refusal::Shape) };
        let [lo, hi] = args.as_slice() else { return Err(Refusal::Shape) };
        let (Ir::Int(lo), Ir::Int(hi)) = (&lo.kind, &hi.kind) else { return Err(Refusal::Shape) };
        let extra = match op {
            Builtin::RangeSet => 1,
            Builtin::RangeSetExcl => 0,
            _ => return Err(Refusal::Shape),
        };
        let n = hi
            .checked_sub(*lo)
            .and_then(|x| x.checked_add(extra))
            .and_then(|x| usize::try_from(x).ok())
            .ok_or(Refusal::Shape)?;
        count = count.checked_mul(n).filter(|x| *x > 0).ok_or(Refusal::Length)?;
        domains.push((*lo, n));
    }
    // Bound all expansions together, including repeated binder names.
    let width = names.iter().fold(1usize, |n, name| n.saturating_add(name.len()).saturating_add(1));
    *budget = budget.checked_sub(count.saturating_mul(width)).ok_or(Refusal::Length)?;
    for i in 0..count {
        let mut stride = count;
        let mut values = Vec::new();
        for (lo, n) in &domains {
            stride /= n;
            values.push(lo + ((i / stride) % n) as i64);
        }
        out.push(Instance { at_, strong: f.strong, names: names.clone(), values });
    }
    Ok(())
}

pub fn derive<'a>(file: &File, model: &str, p: &'a Program) -> Result<Plan<'a>, Refusal> {
    let m = &p.model;
    let mut labels = Vec::new();
    let mut place = None;
    let mut fair = None;
    let mut complex = false;
    for (position, (key, expr)) in slots(file, model)?.into_iter().enumerate() {
        let xs = match expr {
            Some(Expr { kind: ExprKind::Seq(xs), .. }) => xs.as_slice(),
            Some(x) => std::slice::from_ref(x),
            None => &[],
        };
        match key.as_str() {
            "properties" => {
                let [x] = xs else { return Err(Refusal::Duties) };
                let [q] = m.properties.as_slice() else { return Err(Refusal::Duties) };
                if q.span.file != 0 || q.span.lo != x.span.lo || q.span.hi != x.span.hi {
                    return Err(Refusal::Position);
                }
                if matches!(x.kind, ExprKind::Path(_)) && method(x) != q.name {
                    return Err(Refusal::Method);
                }
                place = Some((Occurrence { position, index: 0 }, x));
            }
            "fairness" => {
                if xs.is_empty() || xs.len() != m.fairness.len() {
                    return Err(Refusal::Duties);
                }
                for (x, f) in xs.iter().zip(&m.fairness) {
                    if f.span.file != 0 || f.span.lo < x.span.lo || f.span.hi > x.span.hi {
                        return Err(Refusal::Position);
                    }
                    // Lowering lifts an inline action to a function, losing
                    // the path/closure distinction used by Temporal.actionAt.
                    let plain_action = match &x.kind {
                        ExprKind::Call { args, .. } => matches!(args.as_slice(),
                            [arg] if arg.name.is_none() && matches!(arg.value.kind, ExprKind::Path(_))),
                        _ => false,
                    };
                    complex |= !plain_action
                        || f.changes.is_some()
                        || !f.binders.is_empty()
                        || !f.args.is_empty();
                }
                fair = Some(position);
            }
            "step_properties" | "constraints" | "step_constraints" | "invariants" | "terminal"
            | "assumptions" => return Err(Refusal::Mixed),
            _ => {}
        }
        labels.push(Label { key, position, methods: xs.iter().map(method).collect() });
    }
    let (place, source) = place.ok_or(Refusal::Duties)?;
    let [query] = m.properties.as_slice() else { return Err(Refusal::Duties) };
    if fair.is_some() == m.fairness.is_empty() {
        return Err(Refusal::Duties);
    }
    // Reuse v1's complete checks on the remaining settings, after binding
    // both family lists above. This is a structural check, never a search.
    let mut base_file = file.clone();
    for item in &mut base_file.items {
        if let Item::Model(m) = item {
            m.entries.retain(|e| match e {
                ModelEntry::Set { key, .. } => {
                    !matches!(key.text.as_str(), "properties" | "fairness")
                }
                _ => true,
            });
        }
    }
    let mut base_program = p.clone();
    base_program.model.properties.clear();
    base_program.model.fairness.clear();
    let base = route::select(&base_file, model)?.bind(&base_program)?;
    if base.scope() != &Scope::Full {
        return Err(Refusal::Mixed);
    }
    let asked = Earlier::Unsupported;
    let description = match &query.formula {
        Temporal::Branch(tree) if fair.is_none() => match deadline(file, source, tree)? {
            Some(k) => Description::Past { asked, kind: Kind::Within(k) },
            None => Description::Branch { asked },
        },
        q if q.past_safety().is_some() && fair.is_none() => {
            Description::Past { asked, kind: Kind::Past }
        }
        q if linear(q)? || complex => {
            let mut lists = Expanded {
                asked: vec![place],
                owed: vec![],
                model: vec![],
                vacant: vec![],
                views: vec![],
            };
            let mut budget = 65536;
            for (index, f) in m.fairness.iter().enumerate() {
                let at = Occurrence { position: fair.ok_or(Refusal::Duties)?, index };
                instances(f, at, &mut lists.model, &mut budget)?;
                if f.changes.is_some() {
                    lists.views.push(at);
                }
            }
            Description::Behavior { lists }
        }
        q => Description::Temporal { parts: parts(q) },
    };
    Ok(Plan { program: p, base, labels, place, description })
}
