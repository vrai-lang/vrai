//! Expand constructed-record membership before inference (joshvera/spock 99622e10).
//! Constructing an enum first would require a string payload to already inhabit the
//! very domain being tested. Check exact field names and each field's value instead.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::action::{free_idents, subst_expr};
use crate::ast::*;
use crate::cfg::{AssignKind, CfgVal, TlcConfig};
use crate::infer::extract_string_set;
use crate::parse::map_expr_children_mut;

/// How many definitions a set or a value may be followed through.
const MAX_DEPTH: usize = 16;

fn configured_string(value: &CfgVal) -> Option<Expr> {
    let CfgVal::Str(s) = value else { return None };
    Some(Expr::new(ExprKind::Str(s.clone()), Span::default()))
}

/// Called between the two binder-renaming passes. Local names are distinct
/// from module definitions and copied binders will be freshened before inference.
pub(crate) fn expand_record_membership(module: &mut TlaModule, cfg: &TlcConfig) {
    let mut original = module.defs.clone();
    // Value assignments replace module definitions before this pass. Give
    // extraction their exact values without adding operators to the module.
    for assignment in cfg.constants.iter().filter(|a| a.module.is_none()) {
        let AssignKind::Value(value) = &assignment.kind else { continue };
        let body = match value {
            CfgVal::Set(items) => items
                .iter()
                .map(configured_string)
                .collect::<Option<Vec<_>>>()
                .map(|xs| Expr::new(ExprKind::SetLit(xs), Span::default())),
            _ => configured_string(value),
        };
        if let Some(body) = body {
            original.push(OpDef {
                name: assignment.name.clone(),
                params: vec![],
                body,
                is_local: false,
                is_recursive: false,
                span: Span::default(),
            });
        }
    }
    let mut defs: HashMap<_, _> = original.iter().map(|d| (d.name.clone(), d)).collect();
    // apply_cfg_to_definitions already replaced operators. A constant may
    // also stand for a record constructor or domain supplied by the config.
    for assignment in &cfg.constants {
        if assignment.module.is_none()
            && let AssignKind::Override(target) = &assignment.kind
            && !defs.contains_key(&assignment.name)
            && let Some(def) = defs.get(target).copied()
        {
            defs.insert(assignment.name.clone(), def);
        }
    }
    let expander = Expander { defs };
    for def in &mut module.defs {
        def.body = expander.walk(&def.body, 0);
    }
    for assume in &mut module.assumes {
        assume.expr = expander.walk(&assume.expr, 0);
    }
}

struct Expander<'a> {
    defs: HashMap<String, &'a OpDef>,
}

impl Expander<'_> {
    fn walk(&self, expr: &Expr, depth: usize) -> Expr {
        let expr = map_expr_children_mut(expr, &mut |child| self.walk(child, depth));
        // Inference can widen an enum to hold values assigned elsewhere.
        // Keep the actual string domain in each generated field/filter test.
        if depth > 0
            && let ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set) = &expr.kind
        {
            if let Some(strings) = extract_string_set(set, &self.defs) {
                let items =
                    strings.into_iter().map(|s| Expr::new(ExprKind::Str(s), set.span)).collect();
                return infix(op.clone(), value, &Expr::new(ExprKind::SetLit(items), set.span));
            }
            // A computed domain can still read a widened enum through a
            // helper. Its inferred variants are not evidence of membership.
            if self.reads_string_domain(set, &mut HashSet::new()) {
                return Expr::new(
                    ExprKind::Unsupported("unresolved string domain in record membership".into()),
                    expr.span,
                );
            }
        }
        let result = match &expr.kind {
            ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set)
                if self.holds_records(set, 0) =>
            {
                self.member(value, set, 0).map(|test| match op {
                    InfixOp::NotIn => {
                        Expr::new(ExprKind::Prefix(PrefixOp::Not, Box::new(test)), expr.span)
                    }
                    _ => test,
                })
            }
            _ => None,
        };
        // A definition brought in by the rewrite may test a record of its own.
        match result {
            Some(test) if depth < MAX_DEPTH => self.walk(&test, depth + 1),
            Some(_) => {
                Expr::new(ExprKind::Unsupported("recursive record membership".into()), expr.span)
            }
            None => expr,
        }
    }

    fn reads_string_domain(&self, expr: &Expr, seen: &mut HashSet<String>) -> bool {
        let mut names = HashSet::new();
        free_idents(expr, &mut names);
        names.into_iter().any(|name| {
            let Some(def) = self.defs.get(&name) else { return false };
            seen.insert(name)
                && (extract_string_set(&def.body, &self.defs).is_some()
                    || self.reads_string_domain(&def.body, seen))
        })
    }

    /// Whether `set` is a record set, or has one among the sets it is made of.
    fn holds_records(&self, set: &Expr, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        match &set.kind {
            ExprKind::RecordSet(_) => true,
            ExprKind::Ident(name) => self
                .defs
                .get(name)
                .is_some_and(|d| d.params.is_empty() && self.holds_records(&d.body, depth + 1)),
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                self.holds_records(a, depth + 1) || self.holds_records(b, depth + 1)
            }
            ExprKind::Prefix(PrefixOp::Union, sets) => match &sets.kind {
                ExprKind::SetLit(sets) => sets.iter().any(|s| self.holds_records(s, depth + 1)),
                _ => false,
            },
            ExprKind::SetFilter { bound, .. } => self.holds_records(&bound.domain, depth + 1),
            _ => false,
        }
    }

    /// `value \in set` without a record built in place, or `None` if `value` is one that something
    /// else keeps, such as a variable, so that its type already says what it holds.
    fn member(&self, value: &Expr, set: &Expr, depth: usize) -> Option<Expr> {
        let span = value.span;
        let test =
            |v: &Expr| self.member(v, set, depth + 1).unwrap_or_else(|| infix(InfixOp::In, v, set));
        let refuse = || {
            let what = "membership of a constructed value in a record set";
            Some(Expr::new(ExprKind::Unsupported(what.into()), span))
        };
        if depth > MAX_DEPTH {
            return refuse();
        }
        match &value.kind {
            ExprKind::RecordLit(fields) => Some(self.record_member(value, fields, set, depth)),
            ExprKind::If { cond, then_br, else_br } => {
                let kept = self.member(then_br, set, depth + 1).is_none()
                    && self.member(else_br, set, depth + 1).is_none();
                (!kept).then(|| {
                    let kind = ExprKind::If {
                        cond: cond.clone(),
                        then_br: Box::new(test(then_br)),
                        else_br: Box::new(test(else_br)),
                    };
                    Expr::new(kind, span)
                })
            }
            ExprKind::Case { arms, other } => {
                let values = arms.iter().map(|(_, v)| v).chain(other.as_deref());
                let kept = values.into_iter().all(|v| self.member(v, set, depth + 1).is_none());
                (!kept).then(|| {
                    let kind = ExprKind::Case {
                        arms: arms.iter().map(|(c, v)| (c.clone(), test(v))).collect(),
                        other: other.as_ref().map(|v| Box::new(test(v))),
                    };
                    Expr::new(kind, span)
                })
            }
            ExprKind::Except { base, updates } => match self.except(base, updates, depth) {
                Some(record) => self.member(&record, set, depth + 1),
                None => refuse(),
            },
            ExprKind::Apply { callee, args } => {
                let ExprKind::Ident(name) = &callee.kind else { return None };
                let def = self.defs.get(name)?;
                if def.is_recursive || def.params.len() != args.len() {
                    return refuse();
                }
                let args = def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone()));
                self.member(&subst_expr(&def.body, &args.collect()), set, depth + 1)
            }
            ExprKind::Ident(name) => {
                let def = self.defs.get(name).filter(|d| d.params.is_empty())?;
                self.member(&def.body, set, depth + 1)
            }
            ExprKind::Let { defs, body } => {
                // In order: a definition may use the ones before it.
                let mut values = HashMap::new();
                for def in defs.iter().filter(|d| d.params.is_empty() && !d.is_recursive) {
                    let value = subst_expr(&def.body, &values);
                    values.insert(def.name.clone(), value);
                }
                self.member(&subst_expr(body, &values), set, depth + 1)
            }
            _ => None,
        }
    }

    /// The record `[base EXCEPT ..]` is, when `base` is written out and each update is of a field.
    fn except(&self, base: &Expr, updates: &[ExceptUpdate], depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        let mut fields = match &base.kind {
            ExprKind::RecordLit(fields) => fields.clone(),
            ExprKind::Ident(name) => {
                let def = self.defs.get(name).filter(|d| d.params.is_empty())?;
                return self.except(&def.body, updates, depth + 1);
            }
            _ => return None,
        };
        for update in updates {
            let field = match update.path.as_slice() {
                [ExceptStep::Field(field)] => field,
                [ExceptStep::Index(index)] => match index.as_slice() {
                    [Expr { kind: ExprKind::Str(field), .. }] => field,
                    _ => return None,
                },
                _ => return None,
            };
            let (_, value) = fields.iter_mut().find(|(k, _)| k == field)?;
            *value = replace_at(&update.value, value);
        }
        Some(Expr::new(ExprKind::RecordLit(fields), base.span))
    }

    /// `[fields] \in set`, where `record` is that value.
    fn record_member(
        &self,
        record: &Expr,
        fields: &[(String, Expr)],
        set: &Expr,
        depth: usize,
    ) -> Expr {
        let span = record.span;
        let again = |s: &Expr| self.record_member(record, fields, s, depth + 1);
        let unchanged = || infix(InfixOp::In, record, set);
        if depth > MAX_DEPTH {
            let what = "membership of a record in a set defined too deeply";
            return Expr::new(ExprKind::Unsupported(what.into()), span);
        }
        if !self.holds_records(set, 0) {
            return unchanged();
        }
        match &set.kind {
            ExprKind::RecordSet(sets) => {
                let names = |fs: &[(String, Expr)]| {
                    fs.iter().map(|(k, _)| k.clone()).collect::<BTreeSet<_>>()
                };
                if names(fields).len() != fields.len() || names(sets).len() != sets.len() {
                    return Expr::new(ExprKind::Unsupported("duplicate record field".into()), span);
                }
                if names(fields) != names(sets) {
                    return Expr::new(ExprKind::Bool(false), span);
                }
                let tests = sets.iter().filter_map(|(field, set)| {
                    let (_, value) = fields.iter().find(|(k, _)| k == field)?;
                    if let ExprKind::Prefix(PrefixOp::Powerset, domain) = &set.kind
                        && let ExprKind::SetLit(items) = &value.kind
                        && (!items.is_empty() || extract_string_set(domain, &self.defs).is_some())
                    {
                        // The empty conjunction is true even when the enum
                        // representing the declared domain later grows.
                        let checks = items.iter().map(|v| infix(InfixOp::In, v, domain)).collect();
                        return Some(Expr::new(ExprKind::ConjList(checks), span));
                    }
                    let nested =
                        self.holds_records(set, 0).then(|| self.member(value, set, depth + 1));
                    Some(nested.flatten().unwrap_or_else(|| infix(InfixOp::In, value, set)))
                });
                Expr::new(ExprKind::ConjList(tests.collect()), span)
            }
            ExprKind::Ident(name) => match self.defs.get(name) {
                Some(def) if def.params.is_empty() => again(&def.body),
                _ => unchanged(),
            },
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                Expr::new(ExprKind::DisjList(vec![again(a), again(b)]), span)
            }
            ExprKind::Prefix(PrefixOp::Union, sets) => match &sets.kind {
                ExprKind::SetLit(sets) => {
                    Expr::new(ExprKind::DisjList(sets.iter().map(again).collect()), span)
                }
                _ => unchanged(),
            },
            ExprKind::SetFilter { bound, filter } => match bound.pats.as_slice() {
                [BoundPat::Ident(name)] => {
                    let binding = HashMap::from([(name.clone(), record.clone())]);
                    let filter = project_fields(&subst_expr(filter, &binding));
                    let tests = vec![again(&bound.domain), filter];
                    Expr::new(ExprKind::ConjList(tests), span)
                }
                _ => unchanged(),
            },
            _ => unchanged(),
        }
    }
}

fn infix(op: InfixOp, a: &Expr, b: &Expr) -> Expr {
    Expr::new(ExprKind::Infix(op, Box::new(a.clone()), Box::new(b.clone())), a.span)
}

/// `[f |-> e, ..].f` is `e`.
fn project_fields(expr: &Expr) -> Expr {
    let expr = map_expr_children_mut(expr, &mut project_fields);
    if let ExprKind::FieldAccess(base, field) = &expr.kind
        && let ExprKind::RecordLit(fields) = &base.kind
        && let Some((_, value)) = fields.iter().find(|(k, _)| k == field)
    {
        return value.clone();
    }
    expr
}

/// Replaces `@` with the value an `EXCEPT` updates.
fn replace_at(expr: &Expr, old: &Expr) -> Expr {
    match &expr.kind {
        ExprKind::PrevFuncVal => old.clone(),
        // An inner `EXCEPT` has an `@` of its own.
        ExprKind::Except { .. } => expr.clone(),
        _ => map_expr_children_mut(expr, &mut |child| replace_at(child, old)),
    }
}
