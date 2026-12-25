//! TLA+ rejects a bound name that reuses a definition it can see, but the importer merges
//! `EXTENDS` and `INSTANCE` modules into one namespace, where a name bound in one module can meet a
//! definition from another. Renaming those binders once lets every later pass look a name up
//! without asking what is bound around it.

use std::collections::HashSet;

use crate::ast::{BoundPat, Expr, ExprKind, OpDef, QuantBound, TlaModule};
use crate::parse::map_expr_children_mut;

/// Renames every bound name that is also a definition, constant or variable of `module`.
pub fn rename_shadowing_binders(module: &mut TlaModule) {
    rename_binders(module, &HashSet::new());
}

/// Renames every bound name that is a definition, constant or variable of `module`, or is in
/// `taken`: the names an expression uses that is about to be substituted into `module`.
pub fn rename_binders(module: &mut TlaModule, taken: &HashSet<String>) {
    let mut globals: HashSet<String> = module
        .defs
        .iter()
        .map(|d| d.name.clone())
        .chain(module.constants.iter().map(|c| c.name.clone()))
        .chain(module.variables.iter().cloned())
        .collect();
    globals.extend(taken.iter().cloned());
    let renamer = Renamer { globals, written: format!("{module:?}") };
    for def in &mut module.defs {
        *def = renamer.definition(def, &HashSet::new());
    }
    for assume in &mut module.assumes {
        assume.expr = renamer.expr(&assume.expr, &HashSet::new());
    }
}

struct Renamer {
    /// The names a binder may not have.
    globals: HashSet<String>,
    /// The module as it was, to tell which names are free to use.
    written: String,
}

/// The names bound around an expression that had to be renamed.
type Renamed = HashSet<String>;

impl Renamer {
    /// What a colliding name is renamed to: `name_bound`, lengthened until the module has it nowhere
    /// and it is not taken.
    fn fresh(&self, name: &str) -> String {
        let mut fresh = format!("{name}_bound");
        while self.written.contains(&fresh) || self.globals.contains(&fresh) {
            fresh.push('_');
        }
        fresh
    }

    fn bind(&self, name: &str, renamed: &mut Renamed) -> String {
        if !self.globals.contains(name) {
            return name.to_string();
        }
        renamed.insert(name.to_string());
        self.fresh(name)
    }

    fn pattern(&self, pat: &BoundPat, renamed: &mut Renamed) -> BoundPat {
        match pat {
            BoundPat::Ident(name) => BoundPat::Ident(self.bind(name, renamed)),
            BoundPat::Tuple(names) => {
                BoundPat::Tuple(names.iter().map(|n| self.bind(n, renamed)).collect())
            }
        }
    }

    /// Every domain is read outside the names the bounds bind.
    fn bounds(&self, bounds: &[QuantBound], outer: &Renamed) -> (Vec<QuantBound>, Renamed) {
        let mut inner = outer.clone();
        let bounds = bounds
            .iter()
            .map(|b| QuantBound {
                pats: b.pats.iter().map(|p| self.pattern(p, &mut inner)).collect(),
                domain: self.expr(&b.domain, outer),
            })
            .collect();
        (bounds, inner)
    }

    /// A definition's own name is left alone here; its parameters are binders.
    fn definition(&self, def: &OpDef, outer: &Renamed) -> OpDef {
        let mut inner = outer.clone();
        let mut out = def.clone();
        for param in &mut out.params {
            param.name = self.bind(&param.name, &mut inner);
        }
        out.body = self.expr(&def.body, &inner);
        out
    }

    fn expr(&self, expr: &Expr, renamed: &Renamed) -> Expr {
        let kind = match &expr.kind {
            ExprKind::Ident(name) if renamed.contains(name) => ExprKind::Ident(self.fresh(name)),
            ExprKind::Quant { kind, bounds, body } => {
                let (bounds, inner) = self.bounds(bounds, renamed);
                ExprKind::Quant { kind: *kind, bounds, body: Box::new(self.expr(body, &inner)) }
            }
            ExprKind::UnboundedQuant { kind, vars, body } => {
                let mut inner = renamed.clone();
                let vars = vars.iter().map(|v| self.bind(v, &mut inner)).collect();
                ExprKind::UnboundedQuant {
                    kind: *kind,
                    vars,
                    body: Box::new(self.expr(body, &inner)),
                }
            }
            ExprKind::Choose { pat, domain, body } => {
                let mut inner = renamed.clone();
                let pat = self.pattern(pat, &mut inner);
                ExprKind::Choose {
                    pat,
                    domain: domain.as_ref().map(|d| Box::new(self.expr(d, renamed))),
                    body: Box::new(self.expr(body, &inner)),
                }
            }
            ExprKind::SetFilter { bound, filter } => {
                let (mut bounds, inner) = self.bounds(std::slice::from_ref(bound), renamed);
                match bounds.pop() {
                    Some(bound) => ExprKind::SetFilter {
                        bound: Box::new(bound),
                        filter: Box::new(self.expr(filter, &inner)),
                    },
                    None => expr.kind.clone(),
                }
            }
            ExprKind::SetMap { expr: element, bounds } => {
                let (bounds, inner) = self.bounds(bounds, renamed);
                ExprKind::SetMap { expr: Box::new(self.expr(element, &inner)), bounds }
            }
            ExprKind::FuncLit { bounds, body } => {
                let (bounds, inner) = self.bounds(bounds, renamed);
                ExprKind::FuncLit { bounds, body: Box::new(self.expr(body, &inner)) }
            }
            ExprKind::Lambda { params, body } => {
                let mut inner = renamed.clone();
                let params = params.iter().map(|p| self.bind(p, &mut inner)).collect();
                ExprKind::Lambda { params, body: Box::new(self.expr(body, &inner)) }
            }
            ExprKind::Let { defs, body } => {
                // Recursive `LET` operators may use one another before they are written.
                let mut inner = renamed.clone();
                let names: Vec<String> =
                    defs.iter().map(|d| self.bind(&d.name, &mut inner)).collect();
                let defs = defs
                    .iter()
                    .zip(names)
                    .map(|(def, name)| OpDef { name, ..self.definition(def, &inner) })
                    .collect();
                ExprKind::Let { defs, body: Box::new(self.expr(body, &inner)) }
            }
            // `M!Op(args)`: `Op` names a definition of `M`, whatever is bound here.
            ExprKind::ModuleRef { prefix, op } => {
                let op = match &op.kind {
                    ExprKind::Ident(_) => op.as_ref().clone(),
                    ExprKind::Apply { callee, args } => Expr::new(
                        ExprKind::Apply {
                            callee: callee.clone(),
                            args: args.iter().map(|a| self.expr(a, renamed)).collect(),
                        },
                        op.span,
                    ),
                    _ => self.expr(op, renamed),
                };
                ExprKind::ModuleRef { prefix: prefix.clone(), op: Box::new(op) }
            }
            _ => return map_expr_children_mut(expr, &mut |c| self.expr(c, renamed)),
        };
        Expr::new(kind, expr.span)
    }
}
