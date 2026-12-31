//! Source-only partition for the four single-property v3 families.
//! The caller supplies the AST and lowering of the same frozen snapshot.
use crate::route::{self, Listing, Refusal, Scope};
use serde::{Deserialize, Serialize};
use spock_ir::{
    BinOp, Builtin, ConstId, Domain, ExprKind as Ir, Fairness, FnId, Program, Temporal, Type,
    TypeDefKind, UnOp,
};
use spock_syntax::ast::{
    Expr, ExprKind, File, FnItem, FnKind, Item, ModelEntry, Quant, SelfMode, TypeExprKind,
};
use std::collections::{BTreeSet, HashMap, HashSet};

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

// Scalar subset of V11Value.V. In particular, an atom is a nullary
// constructor, never an integer with the same ordinal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum Binding {
    Bool(bool),
    Int(i64),
    Atom { k: u32, a: [(); 0] },
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    pub at_: Occurrence,
    pub strong: bool,
    pub names: Vec<String>,
    pub values: Vec<Binding>,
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

// A spec sends the entire entry through ModuleWalk / V11Link. Their
// valuePath accepts fewer builtins than direct temporal lowering does.
// Check every formula declaration, even when the selected model never
// calls it. State closures belong to the ordinary expression reader.
fn linked_formula(root: &Expr) -> Result<(), Refusal> {
    let mut work = vec![root];
    while let Some(e) = work.pop() {
        match &e.kind {
            ExprKind::Path(_) => {}
            ExprKind::Closure { params, .. } if params.len() == 1 => {}
            ExprKind::Seq(items) => work.extend(items),
            ExprKind::Call { callee, args } => {
                let ExprKind::Path(path) = &callee.kind else { return Err(Refusal::Shape) };
                if !args.is_empty()
                    && !matches!(
                        path.text().as_str(),
                        "always"
                            | "eventually"
                            | "leads_to"
                            | "weakly_fair"
                            | "strongly_fair"
                            | "steps_to"
                            | "enabled"
                    )
                {
                    return Err(Refusal::Unknown(path.text()));
                }
                work.extend(args.iter().map(|a| &a.value));
            }
            ExprKind::Unary { operand, .. } => work.push(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                work.push(rhs);
                work.push(lhs);
            }
            ExprKind::Within { body, .. }
            | ExprKind::Quant { body, .. }
            | ExprKind::Block(body)
                if body.stmts.is_empty() =>
            {
                work.push(&body.tail)
            }
            _ => return Err(Refusal::Shape),
        }
    }
    Ok(())
}

fn linked_declarations(file: &File) -> Result<(), Refusal> {
    let check = |f: &FnItem| -> Result<(), Refusal> {
        if !f.type_params.is_empty() {
            return Err(Refusal::Shape);
        }
        if matches!(&f.ret.kind, TypeExprKind::Path(p, _) if matches!(p.text().as_str(), "Temporal" | "Fairness"))
        {
            if !f.body.stmts.is_empty() {
                return Err(Refusal::Shape);
            }
            linked_formula(&f.body.tail)?;
        }
        Ok(())
    };
    // V11Link.apart permits a model to share its name with a spec.
    let mut names = HashSet::new();
    for item in &file.items {
        let name = match item {
            Item::Fn(f) => &f.name,
            Item::Type(t) => &t.name,
            Item::Struct(s) => &s.name,
            Item::Const(c) => &c.name,
            Item::Spec(s) => &s.name,
            _ => continue,
        };
        if !names.insert(&name.text) {
            return Err(Refusal::Duplicate);
        }
    }
    for item in &file.items {
        match item {
            Item::Fn(f) => check(f)?,
            Item::Type(t) if !t.type_params.is_empty() => return Err(Refusal::Shape),
            Item::Struct(s) if !s.type_params.is_empty() || !s.derived.is_empty() => {
                return Err(Refusal::Shape);
            }
            Item::Spec(spec) => {
                for entry in &spec.entries {
                    if let ModelEntry::Set { key, value, .. } = entry
                        && key.text == "fairness"
                    {
                        linked_formula(value)?;
                    }
                }
            }
            Item::Impl(i)
                if i.trait_path.is_none()
                    && i.type_params.is_empty()
                    && i.ty_args.is_empty()
                    && i.trait_args.is_empty()
                    && i.bounds.is_empty() =>
            {
                for f in &i.items {
                    check(f)?;
                }
            }
            Item::Test(_) | Item::Interface(_) | Item::Trait(_) | Item::Impl(_) => {
                return Err(Refusal::Shape);
            }
            _ => {}
        }
    }
    Ok(())
}

// Replacement preserves the original slot. Keep non-list entries too.
// A local spec is expanded only after all inherited replacements.
fn slots<'a>(file: &'a File, model: &str) -> Result<Vec<(String, Option<&'a Expr>)>, Refusal> {
    let mut models = HashMap::new();
    let mut linked = false;
    let mut specs = HashMap::new();
    let mut constants = Vec::new();
    for item in &file.items {
        match item {
            Item::Use(_) => linked = true,
            Item::Spec(spec) => {
                // The linker validates even unused local declarations.
                let mut keys = HashSet::new();
                let mut settings = Vec::new();
                for entry in &spec.entries {
                    let ModelEntry::Set { key, value, .. } = entry else {
                        return Err(Refusal::SpecSettings);
                    };
                    if !matches!(key.text.as_str(), "init" | "next" | "fairness")
                        || !keys.insert(key.text.as_str())
                    {
                        return Err(Refusal::SpecSettings);
                    }
                    settings.push((key.text.clone(), Some(value)));
                }
                if !keys.contains("init") || !keys.contains("next") {
                    return Err(Refusal::SpecSettings);
                }
                if specs.insert(spec.name.text.as_str(), settings).is_some() {
                    return Err(Refusal::Duplicate);
                }
            }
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
    let mut entries: Vec<(String, Option<&Expr>)> = Vec::new();
    let mut positions = HashMap::new();
    let mut selected = None;
    let behavior = |k: &str| matches!(k, "init" | "next" | "fairness");
    for m in chain.into_iter().rev() {
        // route::resolve compacts inherited behaviors before assigning slots.
        if m.entries.iter().any(|e| matches!(e, ModelEntry::Spec { .. })) {
            entries.retain(|(k, _)| {
                !behavior(k)
                    || m.entries
                        .iter()
                        .any(|e| matches!(e, ModelEntry::Set { key, .. } if key.text == *k))
            });
            positions.clear();
            positions.extend(entries.iter().enumerate().map(|(i, (k, _))| (k.clone(), i)));
        }
        let mut own = HashSet::new();
        for entry in &m.entries {
            let (key, value) = match entry {
                ModelEntry::Set { key, value, .. } => (key.text.clone(), Some(value)),
                ModelEntry::Atoms { ty, .. } => (format!("atoms:{}", ty.text), None),
                ModelEntry::Const { name, .. } => (format!("const:{}", name.text), None),
                ModelEntry::Type { .. } => return Err(Refusal::SpecSettings),
                ModelEntry::Spec { spec, .. } => {
                    selected = Some(spec);
                    ("spec".into(), None)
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
    let prefix = constants.len();
    for key in constants {
        if positions.insert(key.clone(), entries.len()).is_some() {
            return Err(Refusal::Duplicate);
        }
        entries.push((key, None));
    }
    if linked {
        return Err(if selected.is_some() { Refusal::ImportedSpec } else { Refusal::Owner });
    }
    // ModuleResolve prepends initialized constants whenever the file has
    // a spec. With neither specs nor imports Models.compose appends them.
    if !specs.is_empty() {
        linked_declarations(file)?;
        entries.rotate_right(prefix);
    }
    if let Some(path) = selected {
        if entries.iter().any(|(k, _)| behavior(k)) {
            return Err(Refusal::ConflictingSpec);
        }
        let [name] = path.segments.as_slice() else { return Err(Refusal::ImportedSpec) };
        let expanded = specs.remove(name.text.as_str()).ok_or(Refusal::UnknownSpec)?;
        let i = entries.iter().position(|(k, _)| k == "spec").ok_or(Refusal::Position)?;
        entries.splice(i..=i, expanded);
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

// Plain.bodies counts both modalities of leads_to and each copy of a
// quantified subformula. Keep the product bound separate from binder work.
fn linear(root: &Temporal, domains: &mut Domains<'_>) -> Result<bool, Refusal> {
    use Temporal::*;
    let mut behavior = false;
    let mut bodies = 0usize;
    let mut work = vec![(root, 1usize)];
    while let Some((t, copies)) = work.pop() {
        match t {
            Branch(_) | Past(_) | Probability(..) => return Err(Refusal::Mixed),
            Step(..) => behavior = true,
            State(_, args) => behavior |= !args.is_empty(),
            Not(p) => work.push((p, copies)),
            Always(p) | Eventually(p) => {
                bodies = bodies.saturating_add(copies);
                work.push((p, copies));
            }
            All(_, d, p) | Any(_, d, p) => {
                behavior = true;
                let n = domains.read(d, 64)?.len();
                work.push((p, copies.saturating_mul(n)));
            }
            And(ps) | Or(ps) => work.extend(ps.iter().map(|p| (p, copies))),
            Implies(p, q) | LeadsTo(p, q) => {
                if matches!(t, LeadsTo(..)) {
                    bodies = bodies.saturating_add(copies.saturating_mul(2));
                }
                work.push((p, copies));
                work.push((q, copies));
            }
        }
        if bodies > 8 {
            return Err(Refusal::Length);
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

// Evaluate only closed domains of the frozen lowering. Never seed the VM
// (that would run init) or obtain binder values from proposed evidence.
struct Domains<'a> {
    p: &'a Program,
    left: usize,
}

impl<'a> Domains<'a> {
    fn charge(&mut self, n: usize) -> Result<(), Refusal> {
        self.left = self.left.checked_sub(n).ok_or(Refusal::Length)?;
        Ok(())
    }

    fn constant(&self, id: ConstId) -> Result<&'a spock_ir::Expr, Refusal> {
        self.p.consts.get(id.index()).and_then(|c| c.value.as_ref()).ok_or(Refusal::Lowering)
    }

    fn integer(&mut self, e: &spock_ir::Expr, depth: u8) -> Result<i64, Refusal> {
        match self.scalar(e, depth)? {
            Binding::Int(i) => Ok(i),
            _ => Err(Refusal::Shape),
        }
    }

    fn scalar(&mut self, e: &spock_ir::Expr, depth: u8) -> Result<Binding, Refusal> {
        self.charge(1)?;
        let d = depth.checked_sub(1).ok_or(Refusal::Length)?;
        match &e.kind {
            Ir::Bool(b) => Ok(Binding::Bool(*b)),
            Ir::Int(i) => Ok(Binding::Int(*i)),
            Ir::Atom(_, k) => Ok(Binding::Atom { k: *k, a: [] }),
            Ir::Const(id) => self.scalar(self.constant(*id)?, d),
            Ir::Unary(UnOp::Neg, x) => {
                self.integer(x, d)?.checked_neg().map(Binding::Int).ok_or(Refusal::Lowering)
            }
            Ir::Binary(op, x, y) => {
                let (a, b) = (self.integer(x, d)?, self.integer(y, d)?);
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div => a.checked_div(b),
                    BinOp::Rem => a.checked_rem(b),
                    _ => return Err(Refusal::Shape),
                }
                .map(Binding::Int)
                .ok_or(Refusal::Lowering)
            }
            _ => Err(Refusal::Shape),
        }
    }

    fn range(&mut self, lo: i64, hi: i64, inclusive: bool) -> Result<BTreeSet<Binding>, Refusal> {
        let n = i128::from(hi) - i128::from(lo) + i128::from(inclusive);
        self.charge(usize::try_from(n.max(0)).map_err(|_| Refusal::Length)?)?;
        Ok(if inclusive {
            (lo..=hi).map(Binding::Int).collect()
        } else {
            (lo..hi).map(Binding::Int).collect()
        })
    }

    fn set(&mut self, e: &spock_ir::Expr, depth: u8) -> Result<BTreeSet<Binding>, Refusal> {
        self.charge(1)?;
        let d = depth.checked_sub(1).ok_or(Refusal::Length)?;
        match &e.kind {
            Ir::Const(id) => self.set(self.constant(*id)?, d),
            Ir::Set(xs) => xs.iter().map(|x| self.scalar(x, d)).collect(),
            Ir::Builtin(op @ (Builtin::RangeSet | Builtin::RangeSetExcl), args) => {
                let [lo, hi] = args.as_slice() else { return Err(Refusal::Shape) };
                let (lo, hi) = (self.integer(lo, d)?, self.integer(hi, d)?);
                self.range(lo, hi, *op == Builtin::RangeSet)
            }
            Ir::SetOf { binders, filter: None, value } => {
                let [(id, domain)] = binders.as_slice() else { return Err(Refusal::Shape) };
                if !matches!(value.kind, Ir::Local(x) if x == *id) {
                    return Err(Refusal::Shape);
                }
                self.domain(domain, d)
            }
            Ir::Binary(BinOp::Diff, xs, ys) => {
                let mut xs = self.set(xs, d)?;
                for y in self.set(ys, d)? {
                    xs.remove(&y);
                }
                Ok(xs)
            }
            _ => Err(Refusal::Shape),
        }
    }

    fn domain(&mut self, domain: &Domain, depth: u8) -> Result<BTreeSet<Binding>, Refusal> {
        let d = depth.checked_sub(1).ok_or(Refusal::Length)?;
        let ty = match domain {
            Domain::Type(ty) => self.p.tys.get(ty.index()).ok_or(Refusal::Lowering)?,
            Domain::Set(e) => return self.set(e, d),
            Domain::Seq(_) => return Err(Refusal::Shape),
        };
        match ty {
            Type::Bool => {
                self.charge(2)?;
                Ok(BTreeSet::from([Binding::Bool(false), Binding::Bool(true)]))
            }
            Type::Range { lo, hi } => {
                let lo = self.integer(self.constant(*lo)?, d)?;
                let hi = self.integer(self.constant(*hi)?, d)?;
                self.range(lo, hi, true)
            }
            Type::Def(id) => {
                let ty = self.p.types.get(id.index()).ok_or(Refusal::Lowering)?;
                let TypeDefKind::Atoms(atoms) = &ty.kind else { return Err(Refusal::Shape) };
                self.charge(atoms.len())?;
                let n = u32::try_from(atoms.len()).map_err(|_| Refusal::Length)?;
                Ok((0..n).map(|k| Binding::Atom { k, a: [] }).collect())
            }
            _ => Err(Refusal::Shape),
        }
    }

    fn read(&mut self, domain: &Domain, depth: u8) -> Result<Vec<Binding>, Refusal> {
        let values = self.domain(domain, depth)?;
        if values.is_empty() {
            return Err(Refusal::Duties);
        }
        Ok(values.into_iter().collect())
    }
}

fn instances(
    f: &Fairness,
    at_: Occurrence,
    out: &mut Vec<Instance>,
    evaluator: &mut Domains<'_>,
) -> Result<(), Refusal> {
    let mut count = 1usize;
    let mut names = Vec::new();
    let mut domains = Vec::new();
    for (id, d) in &f.binders {
        names.push(f.locals.get(id.index()).ok_or(Refusal::Shape)?.name.clone());
        let values = evaluator.read(d, 64)?;
        count = count.checked_mul(values.len()).ok_or(Refusal::Length)?;
        domains.push(values);
    }
    let width = names.iter().fold(1usize, |n, name| n.saturating_add(name.len()).saturating_add(1));
    evaluator.charge(count.saturating_mul(width))?;
    for i in 0..count {
        let mut stride = count;
        let mut values = Vec::new();
        for domain in &domains {
            stride /= domain.len();
            values.push(*domain.get((i / stride) % domain.len()).ok_or(Refusal::Shape)?);
        }
        out.push(Instance { at_, strong: f.strong, names: names.clone(), values });
    }
    Ok(())
}

// Follow formulaAt and watchedIn in source order. Keep the setting's own
// method labels, even when one helper contributes several lowered clauses.
struct Clauses<'a> {
    helpers: HashMap<(&'a str, &'a str), &'a Expr>,
    lowered: std::slice::Iter<'a, Fairness>,
    remaining: usize,
    complex: bool,
}

impl<'a> Clauses<'a> {
    fn check(file: &'a File, e: &'a Expr, fs: &'a [Fairness]) -> Result<bool, Refusal> {
        let mut helpers = HashMap::new();
        let mut add = |owner: &'a str, f: &'a FnItem| -> Result<(), Refusal> {
            if f.kind != FnKind::Fn
                || f.self_param.is_some()
                || !f.type_params.is_empty()
                || !f.params.is_empty()
                || !f.body.stmts.is_empty()
                || !matches!(&f.ret.kind, TypeExprKind::Path(p, args)
                    if args.is_empty() && p.text() == "Fairness")
            {
                return Ok(());
            }
            if helpers.insert((owner, f.name.text.as_str()), f.body.tail.as_ref()).is_some() {
                return Err(Refusal::Duplicate);
            }
            Ok(())
        };
        for item in &file.items {
            match item {
                Item::Fn(f) => add("", f)?,
                Item::Impl(i)
                    if i.trait_path.is_none()
                        && i.ty_args.is_empty()
                        && i.type_params.is_empty() =>
                {
                    for f in &i.items {
                        add(&i.ty.text, f)?;
                    }
                }
                _ => {}
            }
        }
        let mut reader = Self { helpers, lowered: fs.iter(), remaining: 65536, complex: false };
        reader.walk(e, 32, 128)?;
        if reader.lowered.next().is_some() {
            return Err(Refusal::Duties);
        }
        Ok(reader.complex)
    }

    fn walk(&mut self, e: &'a Expr, named: u8, depth: u8) -> Result<(), Refusal> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Refusal::Length)?;
        let d = depth.checked_sub(1).ok_or(Refusal::Length)?;
        let path = match &e.kind {
            ExprKind::Seq(items) => {
                for item in items {
                    self.walk(item, named, d)?;
                }
                return Ok(());
            }
            ExprKind::Quant { quant: Quant::All, body, .. } if body.stmts.is_empty() => {
                self.complex = true;
                return self.walk(&body.tail, named, d);
            }
            ExprKind::Path(p) => p,
            ExprKind::Call { callee, args } => {
                let ExprKind::Path(p) = &callee.kind else { return Err(Refusal::Shape) };
                if args.is_empty() {
                    p
                } else {
                    let strong = match p.text().as_str() {
                        "weakly_fair" => false,
                        "strongly_fair" => true,
                        _ => return Err(Refusal::Method),
                    };
                    let f = self.lowered.next().ok_or(Refusal::Duties)?;
                    if f.span.file != 0 {
                        return Err(Refusal::Owner);
                    }
                    if f.span.lo != e.span.lo || f.span.hi != e.span.hi {
                        return Err(Refusal::Position);
                    }
                    let changes =
                        args.iter().any(|a| a.name.as_ref().is_some_and(|n| n.text == "changes"));
                    if f.strong != strong || f.changes.is_some() != changes {
                        return Err(Refusal::Method);
                    }
                    // Lowering lifts closures to synthetic actions. Temporal.actionAt
                    // only reads a plain path, even through a named helper.
                    self.complex |= !matches!(args.as_slice(), [a] if a.name.is_none()
                        && matches!(a.value.kind, ExprKind::Path(_)))
                        || f.changes.is_some()
                        || !f.binders.is_empty()
                        || !f.args.is_empty();
                    return Ok(());
                }
            }
            _ => return Err(Refusal::Shape),
        };
        let key = match path.segments.as_slice() {
            [name] => ("", name.text.as_str()),
            [owner, name] => (owner.text.as_str(), name.text.as_str()),
            _ => return Err(Refusal::Owner),
        };
        let body = *self.helpers.get(&key).ok_or(Refusal::Method)?;
        self.walk(body, named.checked_sub(1).ok_or(Refusal::Cycle)?, d)
    }
}

// v1 has compared each source path to the lowered name in order. Also
// require the actual local declaration: a name alone is not its identity.
fn check_methods(file: &File, p: &Program, key: Listing) -> Result<(), Refusal> {
    let ids: &[FnId] = match key {
        Listing::Assumptions => &p.model.assumptions,
        Listing::Invariants => &p.model.invariants,
        Listing::Terminal => p.model.terminal.as_slice(),
        _ => return Err(Refusal::Mixed),
    };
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
    }
    Ok(())
}

/// For delivery validate the physical predicates as well as the structural
/// question. Keep the original IR and the source order of every occurrence,
/// including fairness inside a local spec and inherited replacements.
pub fn derive<'a>(file: &File, model: &str, p: &'a Program) -> Result<Plan<'a>, Refusal> {
    let plan = bind(file, model, p)?;
    for key in [Listing::Assumptions, Listing::Invariants, Listing::Terminal] {
        check_methods(file, p, key)?;
    }
    Ok(plan)
}

/// Bind the full source question, including v1 duties. A refuted time
/// property alone does not establish those duties on the reachable graph.
pub fn bind<'a>(file: &File, model: &str, p: &'a Program) -> Result<Plan<'a>, Refusal> {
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
                if file.items.iter().any(|i| matches!(i, Item::Spec(_))) {
                    linked_formula(x)?;
                }
                if q.span.file != 0 || q.span.lo != x.span.lo || q.span.hi != x.span.hi {
                    return Err(Refusal::Position);
                }
                if matches!(x.kind, ExprKind::Path(_)) && method(x) != q.name {
                    return Err(Refusal::Method);
                }
                place = Some((Occurrence { position, index: 0 }, x));
            }
            "fairness" => {
                complex = Clauses::check(file, expr.ok_or(Refusal::Shape)?, &m.fairness)?;
                fair = Some(position);
            }
            "step_properties" | "constraints" | "step_constraints" => {
                return Err(Refusal::Mixed);
            }
            _ => {}
        }
        labels.push(Label { key, position, methods: xs.iter().map(method).collect() });
    }
    let (place, source) = place.ok_or(Refusal::Duties)?;
    let [query] = m.properties.as_slice() else { return Err(Refusal::Duties) };
    if fair.is_none() && !m.fairness.is_empty() {
        return Err(Refusal::Duties);
    }
    // Reuse v1's complete checks on the remaining settings, after binding
    // both family lists above. This is a structural check, never a search.
    let mut base_file = file.clone();
    for item in &mut base_file.items {
        match item {
            Item::Model(m) => m.entries.retain(|e| {
                !matches!(e, ModelEntry::Set { key, .. }
                if matches!(key.text.as_str(), "properties" | "fairness"))
            }),
            Item::Spec(s) => s.entries.retain(|e| {
                !matches!(e, ModelEntry::Set { key, .. }
                if key.text == "fairness")
            }),
            _ => {}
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
    let mut domains = Domains { p, left: 65536 };
    let description = match &query.formula {
        // A quantifier around [] still makes Temporal.clauses fail.
        // Branch requires an unsupported property, not unreadable fairness.
        Temporal::Branch(_) if m.fairness.is_empty() && complex => return Err(Refusal::Shape),
        Temporal::Branch(tree) if m.fairness.is_empty() => match deadline(file, source, tree)? {
            Some(_) if fair.is_some() => return Err(Refusal::Mixed),
            Some(k) => Description::Past { asked, kind: Kind::Within(k) },
            None => Description::Branch { asked },
        },
        q if q.past_safety().is_some() && fair.is_none() => {
            Description::Past { asked, kind: Kind::Past }
        }
        q if linear(q, &mut domains)? || complex => {
            let mut lists = Expanded {
                asked: vec![place],
                owed: vec![],
                model: vec![],
                vacant: vec![],
                views: vec![],
            };
            for (index, f) in m.fairness.iter().enumerate() {
                let at = Occurrence { position: fair.ok_or(Refusal::Duties)?, index };
                instances(f, at, &mut lists.model, &mut domains)?;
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
