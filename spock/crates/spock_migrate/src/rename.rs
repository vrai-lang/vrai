//! TLA+ rejects a bound name that reuses a definition it can see, but the importer merges
//! `EXTENDS` and `INSTANCE` modules into one namespace, where a name bound in one module can meet a
//! definition from another. Renaming those binders once lets every later pass look a name up
//! without asking what is bound around it.
//!
//! The emitter also moves expressions inside binders, and TLA+ names that differ can be one Spock
//! name, so [`distinct_binders`] then gives binders Spock names of their own.

use std::collections::{HashMap, HashSet};

use crate::ast::{BoundPat, Expr, ExprKind, OpDef, QuantBound, TlaModule};
use crate::infer::to_snake;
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
    let written = format!("{module:?}");
    let mut renamer = Renamer::Shadowing { globals, written };
    for def in &mut module.defs {
        *def = renamer.definition(def, &Renamed::new());
    }
    for assume in &mut module.assumes {
        assume.expr = renamer.expr(&assume.expr, &Renamed::new());
    }
}

/// The Spock names that binders have or may not take.
#[derive(Clone, Default)]
pub struct SpockNames {
    taken: HashSet<String>,
}

impl SpockNames {
    fn reserve(&mut self, name: &str) {
        self.taken.insert(name.to_string());
        self.taken.insert(to_snake(name));
    }

    /// A name whose Spock form nothing else has: `name` itself if that is free.
    pub fn claim(&mut self, name: &str) -> String {
        // The emitter's own locals start with `_`.
        let name = if name.starts_with('_') { format!("v{name}") } else { name.to_string() };
        if self.taken.insert(to_snake(&name)) {
            return name;
        }
        // Built on the Spock name, which for `self` is `p`: the emitter rewrites `..self` as text.
        let base = to_snake(&name);
        let mut n = 2;
        loop {
            let claimed = format!("{base}_{n}");
            if self.taken.insert(to_snake(&claimed)) {
                return claimed;
            }
            n += 1;
        }
    }

    /// `expr` with a new name for each of its binders, as a second copy of a definition needs.
    pub fn freshen(&mut self, expr: &Expr) -> Expr {
        Renamer::Distinct(self).expr(expr, &Renamed::new())
    }
}

/// Gives every binder in `module` a Spock name that no other binder, definition or variable has, so
/// that no expression can be moved to where one of its names means something else. Parameters may
/// repeat from one definition to the next, since those never meet.
pub fn distinct_binders(module: &mut TlaModule) -> SpockNames {
    let mut names = SpockNames::default();
    // The emitter's names for the successor state of a step property and the state of `enabled`.
    names.reserve("next");
    names.reserve("st");
    for var in &module.variables {
        names.reserve(var);
        names.reserve(&format!("{}_next", to_snake(var)));
    }
    for def in &module.defs {
        names.reserve(&def.name);
    }
    // A constant is written in upper case, which no local is, unless it names a model value.
    for constant in &module.constants {
        if constant.name.chars().any(|c| c.is_ascii_lowercase()) {
            names.reserve(&constant.name);
        }
    }

    let params: Vec<Vec<String>> = (module.defs.iter())
        .map(|def| {
            let mut own = names.clone();
            def.params.iter().map(|p| own.claim(&p.name)).collect()
        })
        .collect();
    for param in params.iter().flatten() {
        names.reserve(param);
    }

    let mut renamer = Renamer::Distinct(&mut names);
    for (def, params) in module.defs.iter_mut().zip(params) {
        let mut renamed = Renamed::new();
        for (param, new) in def.params.iter_mut().zip(params) {
            renamed.insert(std::mem::replace(&mut param.name, new.clone()), new);
        }
        def.body = renamer.expr(&def.body, &renamed);
    }
    for assume in &mut module.assumes {
        assume.expr = renamer.expr(&assume.expr, &Renamed::new());
    }
    names
}

enum Renamer<'n> {
    /// Renames the binders that reuse one of `globals`.
    Shadowing {
        globals: HashSet<String>,
        /// The module as it was, to tell which names are free to use.
        written: String,
    },
    /// Renames the binders whose Spock name is taken.
    Distinct(&'n mut SpockNames),
}

/// The new names of the renamed binders around an expression.
type Renamed = HashMap<String, String>;

impl Renamer<'_> {
    fn bind(&mut self, name: &str, renamed: &mut Renamed) -> String {
        let new = match self {
            Renamer::Shadowing { globals, .. } if !globals.contains(name) => {
                return name.to_string();
            }
            // `name_bound`, lengthened until the module has it nowhere and it is not taken.
            Renamer::Shadowing { globals, written } => {
                let mut fresh = format!("{name}_bound");
                while written.contains(&fresh) || globals.contains(&fresh) {
                    fresh.push('_');
                }
                fresh
            }
            Renamer::Distinct(names) => names.claim(name),
        };
        renamed.insert(name.to_string(), new.clone());
        new
    }

    fn pattern(&mut self, pat: &BoundPat, renamed: &mut Renamed) -> BoundPat {
        match pat {
            BoundPat::Ident(name) => BoundPat::Ident(self.bind(name, renamed)),
            BoundPat::Tuple(names) => {
                BoundPat::Tuple(names.iter().map(|n| self.bind(n, renamed)).collect())
            }
        }
    }

    /// Every domain is read outside the names the bounds bind.
    fn bounds(&mut self, bounds: &[QuantBound], outer: &Renamed) -> (Vec<QuantBound>, Renamed) {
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
    fn definition(&mut self, def: &OpDef, outer: &Renamed) -> OpDef {
        let mut inner = outer.clone();
        let mut out = def.clone();
        for param in &mut out.params {
            param.name = self.bind(&param.name, &mut inner);
        }
        out.body = self.expr(&def.body, &inner);
        out
    }

    fn expr(&mut self, expr: &Expr, renamed: &Renamed) -> Expr {
        let kind = match &expr.kind {
            ExprKind::Ident(name) => ExprKind::Ident(renamed.get(name).unwrap_or(name).clone()),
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
