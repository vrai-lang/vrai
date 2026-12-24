//! A syntax tree printed back to `.spock` source, for the parser round trip: `parse(print(t))`
//! is `t` up to spans. Unlike the formatter, which lays out the original lexemes, this printer
//! sees only the tree, so it writes every parenthesis, space and separator itself from its own
//! copy of RFD0001's grammar and precedence table. Where the tree has no source form (a shape
//! the parser never builds), printing fails with [`Unprintable`].

use spock_syntax::ast::*;

/// A tree the printer can't write as source that parses back to it.
#[derive(Debug)]
pub struct Unprintable(pub String);

type R = Result<String, Unprintable>;

fn no(what: impl Into<String>) -> R {
    Err(Unprintable(what.into()))
}

// RFD0001's levels, loosest first, with the parser's `^` and shifts in place.
const IMPLIES: u8 = 1;
const OR: u8 = 2;
const AND: u8 = 3;
const CMP: u8 = 4;
const UNION: u8 = 5;
const XOR: u8 = 6;
const INTERSECT: u8 = 7;
const RANGE: u8 = 8;
const SHIFT: u8 = 9;
const SUM: u8 = 10;
const PRODUCT: u8 = 11;
const PREFIX: u8 = 12;
const POSTFIX: u8 = 13;
/// An open-ended primary (a closure) that takes everything after it: always parenthesized as
/// an operand.
const OPEN: u8 = 0;

#[derive(Clone, Copy, PartialEq)]
enum Assoc {
    Left,
    Right,
    None,
}

fn op_level(op: BinaryOp) -> (u8, Assoc) {
    use BinaryOp::*;
    match op {
        Implies => (IMPLIES, Assoc::Right),
        Or => (OR, Assoc::Left),
        And => (AND, Assoc::Left),
        Eq | Ne | Lt | Le | Gt | Ge | In => (CMP, Assoc::None),
        Union => (UNION, Assoc::Left),
        Xor => (XOR, Assoc::Left),
        Intersect => (INTERSECT, Assoc::Left),
        Shl | Shr => (SHIFT, Assoc::Left),
        Add | Sub | Concat => (SUM, Assoc::Left),
        Mul | Div | Rem => (PRODUCT, Assoc::Left),
    }
}

fn level(e: &Expr) -> u8 {
    match &e.kind {
        ExprKind::Binary { op, .. } => op_level(*op).0,
        ExprKind::Range { .. } => RANGE,
        ExprKind::Unary { .. } => PREFIX,
        ExprKind::Int(n) if *n < 0 => PREFIX,
        ExprKind::Closure { .. } => OPEN,
        _ => POSTFIX,
    }
}

/// Where an expression is printed.
#[derive(Clone, Copy)]
struct Ctx {
    /// The loosest level that needs no parentheses here.
    min: u8,
    /// A `{` after a name here would start a block: an `if` or `match` scrutinee, a binder's
    /// domain, a type's range bound.
    no_struct: bool,
}

const FREE: Ctx = Ctx { min: 0, no_struct: false };

fn join<T>(xs: &[T], sep: &str, f: impl Fn(&T) -> R) -> R {
    Ok(xs.iter().map(f).collect::<Result<Vec<_>, _>>()?.join(sep))
}

/// Controls which formatter canonicalizations the printer applies.
#[derive(Clone, Copy)]
pub struct Mode {
    pub flatten: bool,
    pub migrate: bool,
}

pub const ORIGINAL: Mode = Mode { flatten: false, migrate: false };
pub const MIGRATED: Mode = Mode { flatten: true, migrate: true };
pub const FORMATTED: Mode = Mode { flatten: true, migrate: false };

impl Mode {
    pub fn file(self, f: &File) -> R {
        join(&f.items, "\n\n", |i| self.item(i)).map(|s| s + "\n")
    }

    fn item(self, i: &Item) -> R {
        Ok(match i {
            Item::Use(u) => {
                let mut s = format!("use {}", u.module.text());
                match &u.imports {
                    UseImports::Path => {}
                    UseImports::Glob => s += "::*",
                    UseImports::List(names) => {
                        let names: Vec<String> = names
                            .iter()
                            .map(|n| match &n.alias {
                                Some(a) => format!("{} as {}", n.name.text, a.text),
                                None => n.name.text.clone(),
                            })
                            .collect();
                        s += &format!("::{{{}}}", names.join(", "));
                    }
                }
                if let Some(a) = &u.alias {
                    s += &format!(" as {}", a.text);
                }
                if u.givens.is_empty() {
                    s + ";"
                } else {
                    let givens = join(&u.givens, " ", |g| {
                        Ok(match g {
                            Given::Type { name, ty, .. } => {
                                format!("type {} = {};", name.text, self.type_expr(ty)?)
                            }
                            Given::Const { name, value, .. } => {
                                format!("const {} = {};", name.text, self.expr(value, FREE)?)
                            }
                        })
                    })?;
                    format!("{s} {{ {givens} }}")
                }
            }
            Item::Const(c) => {
                let value = match &c.value {
                    Some(v) => format!(" = {}", self.expr(v, FREE)?),
                    None => String::new(),
                };
                format!("const {}: {}{};", c.name.text, self.type_expr(&c.ty)?, value)
            }
            Item::Type(t) => match &t.def {
                TypeDef::Atoms if !t.type_params.is_empty() => {
                    return no("an abstract type with type parameters");
                }
                TypeDef::Atoms => format!("type {};", t.name.text),
                TypeDef::Variant(ctors) => {
                    if ctors.is_empty() {
                        return no("a variant type without constructors");
                    }
                    // The leading `|` makes even one constructor without a payload a variant.
                    let ctors = join(ctors, " ", |c| Ok(format!("| {}", self.ctor(c)?)))?;
                    format!("type {}{} = {};", t.name.text, type_params(&t.type_params), ctors)
                }
                TypeDef::Alias(ty) => {
                    format!(
                        "type {}{} = {};",
                        t.name.text,
                        type_params(&t.type_params),
                        self.type_expr(ty)?
                    )
                }
            },
            Item::Struct(s) => {
                let mut fields =
                    s.fields.iter().map(|f| self.field_decl(f)).collect::<Result<Vec<_>, _>>()?;
                for d in &s.derived {
                    if d.kind != FnKind::Fn
                        || d.self_param.is_none()
                        || !d.params.is_empty()
                        || !d.body.stmts.is_empty()
                    {
                        return no("a derived field that isn't `name: T = value`");
                    }
                    fields.push(format!(
                        "{}: {} = {}",
                        d.name.text,
                        self.type_expr(&d.ret)?,
                        self.expr(&d.body.tail, FREE)?
                    ));
                }
                format!(
                    "struct {}{} {{ {} }}",
                    s.name.text,
                    type_params(&s.type_params),
                    fields.join(", ")
                )
            }
            Item::Trait(t) => {
                let methods = join(&t.items, " ", |m| {
                    Ok(format!(
                        "{}{} {}({}) -> {};",
                        if m.is_spec { "spec " } else { "" },
                        kind_word(m.kind),
                        m.name.text,
                        self.params(m.self_param, &m.params)?,
                        self.type_expr(&m.ret)?
                    ))
                })?;
                let laws = join(&t.laws, " ", |l| {
                    Ok(format!(
                        "law {}({}) {}",
                        l.name.text,
                        self.params(None, &l.params)?,
                        self.block(&l.body)?
                    ))
                })?;
                format!(
                    "{} {}{} {{ {} {} }}",
                    t.keyword.text(),
                    t.name.text,
                    type_params(&t.type_params),
                    methods,
                    laws
                )
            }
            Item::Impl(i) => {
                let target = format!("{}{}", i.ty.text, self.type_args(&i.ty_args)?);
                let head = match &i.trait_path {
                    Some(tr) => {
                        format!("{}{} for {}", path(tr), self.type_args(&i.trait_args)?, target)
                    }
                    None => target,
                };
                format!(
                    "impl{} {} {{\n{}\n}}",
                    bounded_type_params(&i.type_params, &i.bounds),
                    head,
                    join(&i.items, "\n", |f| self.fn_item(f))?
                )
            }
            Item::Fn(f) => self.fn_item(f)?,
            Item::Spec(s) => {
                format!(
                    "spec {} {{ {} }}",
                    s.name.text,
                    join(&s.entries, " ", |e| self.spec_entry(e))?
                )
            }
            Item::Model(m) => {
                let base = m.base.as_ref().map_or(String::new(), |b| format!("..{}; ", b.text));
                format!(
                    "model {} {{ {}{} }}",
                    m.name.text,
                    base,
                    join(&m.entries, " ", |e| self.model_entry(e))?
                )
            }
            Item::Test(t) => {
                let base = t.base.as_ref().map_or(String::new(), |b| format!("..{}; ", b.text));
                let entries = join(&t.entries, " ", |e| {
                    Ok(format!("{} = {};", e.key.text, test_value(&e.value)?))
                })?;
                format!("test {} {{ {base}{entries} }}", t.name.text)
            }
            Item::Interface(i) => {
                let ops = join(&i.ops, " ", |o| {
                    let self_param =
                        o.self_param.map(|span| SelfParam { mode: SelfMode::Move, span });
                    Ok(format!(
                        "action {}({}) -> {};",
                        o.name.text,
                        self.params(self_param, &o.params)?,
                        self.type_expr(&o.ret)?
                    ))
                })?;
                format!("interface {} {{ {} }}", i.name.text, ops)
            }
        })
    }

    fn spec_entry(self, e: &ModelEntry) -> R {
        match e {
            ModelEntry::Set { key, value, .. } => {
                Ok(format!("{} = {};", key.text, self.expr(value, FREE)?))
            }
            _ => no("a spec entry other than `key = value;`"),
        }
    }

    fn model_entry(self, e: &ModelEntry) -> R {
        Ok(match e {
            ModelEntry::Atoms { ty, atoms, .. } => format!(
                "type {} = {{{}}};",
                ty.text,
                atoms.iter().map(|a| a.text.as_str()).collect::<Vec<_>>().join(", ")
            ),
            ModelEntry::Const { name, value, .. } => {
                format!("const {} = {};", name.text, self.expr(value, FREE)?)
            }
            ModelEntry::Set { key, value, .. } => {
                if key.text == "refines" {
                    return no("a `refines` setting that isn't a refinement list");
                }
                format!("{} = {};", key.text, self.expr(value, FREE)?)
            }
            ModelEntry::Spec { spec, .. } => format!("spec = {};", path(spec)),
            ModelEntry::Refines { refinements, .. } => format!(
                "refines = [{}];",
                refinements
                    .iter()
                    .map(|r| format!("{} via {}", path(&r.spec), path(&r.map)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ModelEntry::Type { ty, ty_args, target, .. } => {
                format!(
                    "type {}{} = {};",
                    path(ty),
                    self.type_args(ty_args)?,
                    self.type_expr(target)?
                )
            }
        })
    }

    fn ctor(self, c: &CtorDecl) -> R {
        Ok(match &c.payload {
            Payload::None => c.name.text.clone(),
            Payload::Positional(ts) => {
                format!("{}({})", c.name.text, join(ts, ", ", |t| self.type_expr(t))?)
            }
            Payload::Named(fs) => {
                format!("{} {{ {} }}", c.name.text, join(fs, ", ", |f| self.field_decl(f))?)
            }
        })
    }

    fn field_decl(self, f: &FieldDecl) -> R {
        Ok(format!("{}: {}", f.name.text, self.type_expr(&f.ty)?))
    }

    fn type_args(self, ts: &[TypeExpr]) -> R {
        if ts.is_empty() {
            return Ok(String::new());
        }
        Ok(format!("<{}>", join(ts, ", ", |t| self.type_expr(t))?))
    }

    fn params(self, self_param: Option<SelfParam>, ps: &[Param]) -> R {
        let mut all = Vec::new();
        match self_param.map(|s| s.mode) {
            Some(SelfMode::Move) => all.push("self".to_string()),
            Some(SelfMode::Borrow) => all.push("&self".to_string()),
            None => {}
        }
        for p in ps {
            all.push(self.param(p)?);
        }
        Ok(all.join(", "))
    }

    fn param(self, p: &Param) -> R {
        Ok(format!("{}: {}", p.name.text, self.type_expr(&p.ty)?))
    }

    fn fn_item(self, f: &FnItem) -> R {
        Ok(format!(
            "{}{} {}{}({}) -> {} {}",
            if f.is_spec { "spec " } else { "" },
            kind_word(f.kind),
            f.name.text,
            type_params(&f.type_params),
            self.params(f.self_param, &f.params)?,
            self.type_expr(&f.ret)?,
            self.block(&f.body)?
        ))
    }

    fn type_expr(self, t: &TypeExpr) -> R {
        Ok(match &t.kind {
            TypeExprKind::Path(p, args) if args.is_empty() => path(p),
            TypeExprKind::Path(p, args) => {
                format!("{}<{}>", path(p), join(args, ", ", |t| self.type_expr(t))?)
            }
            TypeExprKind::Fn { params, ret } => {
                format!(
                    "fn({}) -> {}",
                    join(params, ", ", |t| self.type_expr(t))?,
                    self.type_expr(ret)?
                )
            }
            TypeExprKind::AnyTrait(p, args) => format!("any {}{}", path(p), self.type_args(args)?),
            TypeExprKind::Tuple(ts) if ts.len() < 2 => return no("a tuple type of fewer than two"),
            TypeExprKind::Tuple(ts) => format!("({})", join(ts, ", ", |t| self.type_expr(t))?),
            TypeExprKind::Range { lo, hi, inclusive } => {
                let bound = Ctx { min: SUM, no_struct: true };
                let mut lo = self.expr(lo, bound)?;
                // The parser tries a range type only at a number, a name or `-`, or at a `(`
                // whose match a range operator or an arithmetic one follows.
                if !starts_range(&lo) {
                    lo = format!("({lo})");
                }
                let op = if *inclusive { "..=" } else { ".." };
                format!("{}{}{}", lo, op, self.expr(hi, bound)?)
            }
        })
    }

    fn block(self, b: &Block) -> R {
        let mut parts = Vec::new();
        for s in &b.stmts {
            parts.push(self.stmt(s)?);
        }
        parts.push(self.expr(&b.tail, FREE)?);
        Ok(format!("{{ {} }}", parts.join(" ")))
    }

    fn stmt(self, s: &Stmt) -> R {
        Ok(match s {
            Stmt::Let { pattern: p, ty, value, .. } => {
                let ty = match ty {
                    Some(t) => format!(": {}", self.type_expr(t)?),
                    None => String::new(),
                };
                format!("let {}{} = {};", pattern(p)?, ty, self.expr(value, FREE)?)
            }
            Stmt::Require { cond, .. } => format!("require {};", self.expr(cond, FREE)?),
            Stmt::RequireLet { pattern: p, value, .. } => {
                format!("require let {} = {};", pattern(p)?, self.expr(value, FREE)?)
            }
        })
    }

    /// A match arm's, an `any` arm's or an `else`'s body: braces there start a block.
    fn branch(self, e: &Expr) -> R {
        if let ExprKind::Block(b) = &e.kind {
            return self.block(b);
        }
        let s = self.expr(e, FREE)?;
        Ok(if s.starts_with('{') { format!("({s})") } else { s })
    }

    fn args(self, xs: &[Arg]) -> R {
        join(xs, ", ", |a| {
            let v = self.expr(&a.value, FREE)?;
            Ok(match &a.name {
                Some(n) => format!("{}: {}", n.text, v),
                None => v,
            })
        })
    }

    fn binders(self, bs: &[Binder]) -> R {
        join(bs, ", ", |b| {
            let p = pattern_one(&b.pattern)?;
            Ok(match &b.domain {
                Domain::In(e) => {
                    format!("{} in {}", p, self.expr(e, Ctx { min: UNION, no_struct: true })?)
                }
                Domain::Type(t) => format!("{}: {}", p, self.type_expr(t)?),
            })
        })
    }

    /// An expression at `ctx`, parenthesized where the context would read it otherwise.
    fn expr(self, e: &Expr, ctx: Ctx) -> R {
        let needs_parens = level(e) < ctx.min
            || (ctx.no_struct
                && matches!(e.kind, ExprKind::Struct { .. } | ExprKind::Within { .. }));
        if needs_parens {
            return Ok(format!("({})", self.raw(e, FREE.no_struct)?));
        }
        self.raw(e, ctx.no_struct)
    }

    /// An expression whose own operator is printed bare; `no_struct` passes on to the operands
    /// it leaves exposed.
    fn raw(self, e: &Expr, no_struct: bool) -> R {
        let at = |min| Ctx { min, no_struct };
        let postfix_base = |b: &Expr| self.expr(b, at(POSTFIX));
        Ok(match &e.kind {
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Int(n) => n.to_string(),
            ExprKind::BitVec(raw) | ExprKind::Float(raw) => raw.clone(),
            ExprKind::Char(c) => format!("{c:?}"),
            ExprKind::Str(s) => format!("{s:?}"),
            ExprKind::Path(p) => path(p),
            ExprKind::GenericPath { path: p, type_args: ts, member } => {
                let member = member.as_ref().map_or(String::new(), |m| format!("::{}", m.text));
                format!("{}::{}{}", path(p), self.type_args(ts)?, member)
            }
            ExprKind::SelfValue => "self".into(),
            ExprKind::Hole => "_".into(),
            ExprKind::Tuple(xs) => match xs.len() {
                0 => return no("an empty tuple"),
                1 => return no("a one-element tuple"),
                _ => format!("({})", join(xs, ", ", |x| self.expr(x, FREE))?),
            },
            ExprKind::Set(xs) => format!("{{{}}}", join(xs, ", ", |x| self.expr(x, FREE))?),
            ExprKind::Seq(xs) => format!("[{}]", join(xs, ", ", |x| self.expr(x, FREE))?),
            ExprKind::Map(kvs) => {
                if kvs.is_empty() {
                    return no("an empty map literal");
                }
                let kvs = join(kvs, ", ", |(k, v)| {
                    Ok(format!("{} -> {}", self.expr(k, FREE)?, self.expr(v, FREE)?))
                })?;
                format!("{{{kvs}}}")
            }
            ExprKind::SetOf { value, binders: bs, filter } => {
                format!(
                    "{{{} for {}{}}}",
                    self.expr(value, FREE)?,
                    self.binders(bs)?,
                    self.filter_text(filter)?
                )
            }
            ExprKind::SeqOf { value, binders: bs, filter } => {
                format!(
                    "[{} for {}{}]",
                    self.expr(value, FREE)?,
                    self.binders(bs)?,
                    self.filter_text(filter)?
                )
            }
            ExprKind::MapOf { key, value, binders: bs } => {
                format!(
                    "{{{} -> {} for {}}}",
                    self.expr(key, FREE)?,
                    self.expr(value, FREE)?,
                    self.binders(bs)?
                )
            }
            ExprKind::Struct { path: p, type_args: ts, fields, base } => {
                let mut parts = Vec::new();
                if let Some(b) = base {
                    parts.push(format!("..{}", self.expr(b, FREE)?));
                }
                for (name, value) in fields {
                    parts.push(match value {
                        Some(v) => format!("{}: {}", name.text, self.expr(v, FREE)?),
                        None => name.text.clone(),
                    });
                }
                let turbofish = if ts.is_empty() {
                    String::new()
                } else {
                    format!("::{}", self.type_args(ts)?)
                };
                format!("{}{} {{ {} }}", path(p), turbofish, parts.join(", "))
            }
            ExprKind::Call { callee, args: xs } => {
                // `a.f(x)` is a method call; a call of the field `a.f` needs parentheses.
                let callee = match &callee.kind {
                    ExprKind::Field { .. } => format!("({})", self.expr(callee, FREE)?),
                    _ => postfix_base(callee)?,
                };
                format!("{}({})", callee, self.args(xs)?)
            }
            ExprKind::Method { receiver, method, args: xs } => {
                format!("{}.{}({})", postfix_base(receiver)?, method.text, self.args(xs)?)
            }
            ExprKind::Field { base, field } => format!("{}.{}", postfix_base(base)?, field.text),
            // A bare integer followed by a dot and digits lexes as a float.
            ExprKind::Component { base, index, .. } if matches!(base.kind, ExprKind::Int(_)) => {
                format!("({}).{index}", self.expr(base, FREE)?)
            }
            ExprKind::Component { base, index, .. } => format!("{}.{}", postfix_base(base)?, index),
            ExprKind::Index { base, index } => {
                format!("{}[{}]", postfix_base(base)?, self.expr(index, FREE)?)
            }
            ExprKind::Unary { op, operand } => {
                let inner = self.expr(operand, at(PREFIX))?;
                match op {
                    UnaryOp::Not => format!("!{inner}"),
                    // `-5u8` is a literal, not the negation of `5u8`.
                    UnaryOp::Neg if inner.starts_with(|c: char| c.is_ascii_digit()) => {
                        format!("-({inner})")
                    }
                    UnaryOp::Neg => format!("-{inner}"),
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (l, assoc) = op_level(*op);
                let (lmin, rmin) = match assoc {
                    Assoc::Left => (l, l + 1),
                    Assoc::Right => (l + 1, l),
                    Assoc::None => (l + 1, l + 1),
                };
                format!("{} {} {}", self.expr(lhs, at(lmin))?, op.text(), self.expr(rhs, at(rmin))?)
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let op = if *inclusive { "..=" } else { ".." };
                format!("{}{}{}", self.expr(lo, at(RANGE + 1))?, op, self.expr(hi, at(RANGE + 1))?)
            }
            ExprKind::If { cond, then, otherwise } => {
                let mut s = format!(
                    "if {} {}",
                    self.expr(cond, Ctx { min: 0, no_struct: true })?,
                    self.block(then)?
                );
                match otherwise.as_deref() {
                    None => {}
                    Some(o @ Expr { kind: ExprKind::If { .. }, .. }) => {
                        s += &format!(" else {}", self.raw(o, false)?)
                    }
                    Some(Expr { kind: ExprKind::Block(b), .. }) => {
                        s += &format!(" else {}", self.block(b)?)
                    }
                    Some(_) => return no("an `else` that is neither a block nor an `if`"),
                }
                s
            }
            ExprKind::Match { scrutinee, arms } => {
                let arms = join(arms, " ", |a| {
                    let guard = match &a.guard {
                        Some(g) => format!(" if {}", self.expr(g, FREE)?),
                        None => String::new(),
                    };
                    Ok(format!("{}{guard} => {},", pattern(&a.pattern)?, self.branch(&a.body)?))
                })?;
                format!(
                    "match {} {{ {} }}",
                    self.expr(scrutinee, Ctx { min: 0, no_struct: true })?,
                    arms
                )
            }
            ExprKind::Block(b) => {
                if b.stmts.is_empty() {
                    // `{ e }` here is a set.
                    return no("a block without statements outside a branch");
                }
                self.block(b)?
            }
            ExprKind::Within { changes, body } => {
                format!("within({}) {}", changes, self.block(body)?)
            }
            ExprKind::Quant { quant, binders: bs, body } => {
                let word = match quant {
                    Quant::All => "all",
                    Quant::Exists => "exists",
                    Quant::Choose => "choose",
                    Quant::Sum => {
                        // `sum` is a keyword only before a name and `in` or `:`.
                        if !matches!(bs.first().map(|b| &b.pattern.kind), Some(PatternKind::Path(p)) if p.segments.len() == 1)
                        {
                            return no("`sum` whose first binder isn't a name");
                        }
                        "sum"
                    }
                };
                format!("{} {} {}", word, self.binders(bs)?, self.block(body)?)
            }
            ExprKind::Any { binders: bs, body } => match (bs.is_empty(), body) {
                (true, AnyBody::Arms(arms)) if !arms.is_empty() => {
                    format!("any {{ {} }}", join(arms, ", ", |e| self.branch(e))?)
                }
                (false, AnyBody::Arms(arms)) if !arms.is_empty() => {
                    // One arm takes a trailing comma, or it is the block's value.
                    let sep = if arms.len() == 1 { "," } else { "" };
                    format!(
                        "any {} {{ {}{} }}",
                        self.binders(bs)?,
                        join(arms, ", ", |e| self.branch(e))?,
                        sep
                    )
                }
                (false, AnyBody::Block(b)) if b.stmts.is_empty() => {
                    // RFD0019 permits a bound choice whose entire body is
                    // an unbound choice to spell its arms directly.
                    if self.flatten
                        && let ExprKind::Any { binders: inner, body: AnyBody::Arms(arms) } =
                            &b.tail.kind
                        && inner.is_empty()
                        && arms.len() >= 2
                    {
                        format!(
                            "any {} {{ {} }}",
                            self.binders(bs)?,
                            join(arms, ", ", |e| self.branch(e))?
                        )
                    } else {
                        format!("any {} {{ {} }}", self.binders(bs)?, self.branch(&b.tail)?)
                    }
                }
                (false, AnyBody::Block(b)) => {
                    format!("any {} {}", self.binders(bs)?, self.block(b)?)
                }
                _ => return no("an `any` without arms, or a block without binders"),
            },
            ExprKind::Random { name, set, outcome } => format!(
                "random {} in {} {}",
                name.text,
                self.expr(set, Ctx { min: UNION, no_struct: true })?,
                self.block(outcome)?
            ),
            ExprKind::Try(inner) => format!("{}?", postfix_base(inner)?),
            ExprKind::Closure { style, params, ret, body } => {
                let ps = join(params, ", ", |p| {
                    let mut s = pattern_one(&p.pattern)?;
                    if let Some(t) = &p.ty {
                        s += &format!(": {}", self.type_expr(t)?);
                    }
                    Ok(s)
                })?;
                match style {
                    ClosureStyle::Pipe if self.migrate => match &body.kind {
                        ExprKind::Block(b) => format!("fn({ps}) {}", self.block(b)?),
                        _ => format!("fn({ps}) {{ {} }}", self.expr(body, FREE)?),
                    },
                    ClosureStyle::Pipe => {
                        format!("|{ps}| {}", self.expr(body, Ctx { min: 0, no_struct })?)
                    }
                    ClosureStyle::Fn => {
                        let ExprKind::Block(b) = &body.kind else {
                            return no("a function closure without a block");
                        };
                        let ret = match ret {
                            Some(t) => format!(" -> {}", self.type_expr(t)?),
                            None => String::new(),
                        };
                        format!("fn({ps}){ret} {}", self.block(b)?)
                    }
                }
            }
        })
    }

    fn filter_text(self, f: &Option<Box<Expr>>) -> R {
        Ok(match f {
            Some(e) => format!(" if {}", self.expr(e, FREE)?),
            None => String::new(),
        })
    }
}

fn path(p: &Path) -> String {
    p.text()
}

fn test_value(value: &TestValue) -> R {
    Ok(match value {
        TestValue::Str(s, _) => format!("{s:?}"),
        TestValue::Int(n, _) => n.to_string(),
        TestValue::Bool(b, _) => b.to_string(),
        TestValue::Path(p) => path(p),
        TestValue::Call { callee, arg, .. } => format!("{}({})", callee.text, path(arg)),
        TestValue::Map { entries, .. } => {
            let pairs =
                join(entries, ", ", |(k, v)| Ok(format!("{}: {}", k.text, test_value(v)?)))?;
            format!("{{ {pairs} }}")
        }
        TestValue::List { items, .. } => format!("[{}]", join(items, ", ", test_value)?),
    })
}

fn type_params(ps: &[Ident]) -> String {
    if ps.is_empty() {
        return String::new();
    }
    format!("<{}>", ps.iter().map(|p| p.text.as_str()).collect::<Vec<_>>().join(", "))
}

fn bounded_type_params(ps: &[Ident], bounds: &[Bound]) -> String {
    if ps.is_empty() {
        return String::new();
    }
    let one = |p: &Ident| match bounds.iter().find(|b| b.param.text == p.text) {
        Some(b) => {
            format!("{}: {}", p.text, b.traits.iter().map(path).collect::<Vec<_>>().join(" + "))
        }
        None => p.text.clone(),
    };
    format!("<{}>", ps.iter().map(one).collect::<Vec<_>>().join(", "))
}

fn kind_word(kind: FnKind) -> &'static str {
    match kind {
        FnKind::Fn => "fn",
        FnKind::Action => "action",
    }
}

const KEYWORDS: &[&str] = &[
    "action", "all", "any", "as", "choose", "const", "else", "exists", "false", "fn", "for", "if",
    "impl", "in", "let", "match", "model", "require", "self", "spec", "struct", "trait", "true",
    "type", "use",
];

/// Whether printed source starts with what the parser tries a range type at: an integer (not
/// a fixed-width literal), a name, or `-`.
fn starts_range(s: &str) -> bool {
    if s.starts_with('-') {
        return true;
    }
    let word: String = s.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
    match word.chars().next() {
        Some(c) if c.is_ascii_digit() => !word.contains(['i', 'u']),
        Some(c) if c.is_ascii_alphabetic() || (c == '_' && word.len() > 1) => {
            !KEYWORDS.contains(&word.as_str())
        }
        _ => false,
    }
}

/// A pattern where alternatives are allowed: `A | B`.
fn pattern(p: &Pattern) -> R {
    match &p.kind {
        PatternKind::Or(ps) if ps.len() >= 2 => join(ps, " | ", pattern_one),
        PatternKind::Or(_) => no("an or-pattern of fewer than two"),
        _ => pattern_one(p),
    }
}

/// A pattern where alternatives need parentheses: a binder's, or one alternative.
fn pattern_one(p: &Pattern) -> R {
    Ok(match &p.kind {
        PatternKind::Wild => "_".into(),
        PatternKind::Path(q) => path(q),
        PatternKind::Int(n) => n.to_string(),
        PatternKind::BitVec(raw) | PatternKind::Float(raw) => raw.clone(),
        PatternKind::Char(c) => format!("{c:?}"),
        PatternKind::Str(s) => format!("{s:?}"),
        PatternKind::Bool(b) => b.to_string(),
        PatternKind::Positional(q, ps) => format!("{}({})", path(q), join(ps, ", ", pattern)?),
        PatternKind::Named { path: q, fields, rest } => {
            let mut parts = Vec::new();
            for (name, sub) in fields {
                parts.push(match sub {
                    Some(s) => format!("{}: {}", name.text, pattern(s)?),
                    None => name.text.clone(),
                });
            }
            if *rest {
                parts.push("..".into());
            }
            format!("{} {{ {} }}", path(q), parts.join(", "))
        }
        PatternKind::Tuple(ps) if ps.len() == 1 => return no("a one-element tuple pattern"),
        PatternKind::Tuple(ps) => format!("({})", join(ps, ", ", pattern)?),
        PatternKind::Or(_) => format!("({})", pattern(p)?),
    })
}
