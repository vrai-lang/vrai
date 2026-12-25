//! Exclusive upper bounds that have no predecessor.
//!
//! A range type keeps inclusive bounds, so `lo..hi` stores the constant `hi - 1`. When `hi` is
//! the least `Int` that constant has no value, although the range is empty (RFD0001: `hi <= lo`).
//! Such a range gets the bounds `1..=0`, as the translator has it (`exclBounds`). The written
//! lower bound stays in the table, so it still fails if it has no value.

use std::collections::{BTreeSet, HashSet};

use spock_ir::{BinOp, Builtin, Const, ConstId, Expr, ExprKind, Program, Type, UnOp};

/// `ranges` has each range type as written: its two constants, and whether the upper one is
/// exclusive. Call it once every constant has its value.
pub(crate) fn empty_before_min(p: &mut Program, ranges: &[(ConstId, ConstId, bool)]) {
    // A constant that some range also reads as written, such as `..=(MIN - 1)`, must still fail.
    let written: HashSet<ConstId> = ranges
        .iter()
        .flat_map(|&(lo, hi, exclusive)| [Some(lo), (!exclusive).then_some(hi)])
        .flatten()
        .collect();
    let exclusive: BTreeSet<ConstId> = ranges
        .iter()
        .filter(|&&(_, hi, exclusive)| exclusive && !written.contains(&hi))
        .map(|&(_, hi, _)| hi)
        .collect();
    for hi in exclusive {
        let Some(pred) = p.consts[hi.index()].value.clone() else { continue };
        // A literal end is already folded to its predecessor.
        let ExprKind::Binary(BinOp::Sub, end, _) = &pred.kind else { continue };
        match fold(p, end, &mut 1000) {
            End::Between(MIN, MIN) => empty(p, hi),
            End::Between(low, _) if low == MIN => guard(p, hi, end, &pred),
            End::Unknown => guard(p, hi, end, &pred),
            End::Between(..) | End::Stuck => {}
        }
    }
}

/// The least `Int`.
const MIN: i128 = i64::MIN as i128;

enum End {
    /// The value is in this interval, if there is one.
    Between(i128, i128),
    /// Known only by running it, such as a function's result.
    Unknown,
    /// No value: it overflows, or names a constant that `spock prove` leaves unbound.
    Stuck,
}

/// What an `Int` expression `e` can be. `budget` bounds the walk, which a cycle of constants,
/// reported later, would otherwise never end.
fn fold(p: &Program, e: &Expr, budget: &mut u32) -> End {
    let Some(left) = budget.checked_sub(1) else { return End::Stuck };
    *budget = left;
    match &e.kind {
        ExprKind::Int(n) => End::Between((*n).into(), (*n).into()),
        ExprKind::Const(id) => match &p.consts[id.index()].value {
            Some(value) => fold(p, value, budget),
            None => End::Stuck,
        },
        ExprKind::Builtin(Builtin::Len, _) => End::Between(0, i64::MAX.into()),
        ExprKind::If { then, otherwise, .. } => {
            match (fold(p, then, budget), fold(p, otherwise, budget)) {
                (End::Between(a, b), End::Between(c, d)) => End::Between(a.min(c), b.max(d)),
                _ => End::Unknown,
            }
        }
        ExprKind::Unary(UnOp::Neg, a) => match fold(p, a, budget) {
            End::Between(low, high) => within(-high, -low),
            other => other,
        },
        ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
            match (fold(p, a, budget), fold(p, b, budget)) {
                (End::Between(a, b), End::Between(c, d)) => {
                    let ends = match op {
                        BinOp::Add => [a + c, b + d, a + c, b + d],
                        BinOp::Sub => [a - d, b - c, a - d, b - c],
                        _ => [a * c, a * d, b * c, b * d],
                    };
                    let [w, x, y, z] = ends;
                    within(w.min(x).min(y).min(z), w.max(x).max(y).max(z))
                }
                (End::Stuck, _) | (_, End::Stuck) => End::Stuck,
                _ => End::Unknown,
            }
        }
        _ => End::Unknown,
    }
}

/// The part of an interval that fits an `Int`, since anything else overflows.
fn within(low: i128, high: i128) -> End {
    let (low, high) = (low.max(MIN), high.min(i64::MAX.into()));
    if low <= high { End::Between(low, high) } else { End::Stuck }
}

/// Makes every range that ends at constant `hi` the empty `1..=0`.
fn empty(p: &mut Program, hi: ConstId) {
    let span = p.consts[hi.index()].span;
    let ty = p.consts[hi.index()].ty;
    let int = |n, at| Expr { kind: ExprKind::Int(n), ty, span: at };
    let at = p.consts[hi.index()].value.as_ref().map(|v| v.span).unwrap_or_default();
    let one = ConstId(p.consts.len() as u32);
    p.consts.push(Const {
        name: "1".into(),
        ty,
        locals: Vec::new(),
        value: Some(int(1, at)),
        span,
    });
    let zero = &mut p.consts[hi.index()];
    zero.name = "0".into();
    zero.locals = Vec::new();
    zero.value = Some(int(0, at));
    for t in &mut p.tys {
        if let Type::Range { lo, hi: end } = t
            && *end == hi
        {
            *lo = one;
        }
    }
}

/// As [`empty`], deciding when the constants are evaluated: `end` is what was written, and
/// `pred` is `end - 1`.
fn guard(p: &mut Program, hi: ConstId, end: &Expr, pred: &Expr) {
    let bool_ty = p.intern(Type::Bool);
    let int = |n| Expr { kind: ExprKind::Int(n), ty: pred.ty, span: pred.span };
    let at_min = Expr {
        kind: ExprKind::Binary(BinOp::Eq, Box::new(end.clone()), Box::new(int(i64::MIN))),
        ty: bool_ty,
        span: pred.span,
    };
    let choose = |then: Expr, otherwise: Expr| Expr {
        kind: ExprKind::If {
            cond: Box::new(at_min.clone()),
            then: Box::new(then),
            otherwise: Box::new(otherwise),
        },
        ty: pred.ty,
        span: pred.span,
    };
    let lows: BTreeSet<ConstId> = p
        .tys
        .iter()
        .filter_map(|t| match t {
            Type::Range { lo, hi: end } if *end == hi => Some(*lo),
            _ => None,
        })
        .collect();
    for lo in lows {
        let written = &p.consts[lo.index()];
        let value =
            choose(int(1), Expr { kind: ExprKind::Const(lo), ty: pred.ty, span: pred.span });
        let guarded = ConstId(p.consts.len() as u32);
        p.consts.push(Const {
            name: written.name.clone(),
            ty: written.ty,
            locals: p.consts[hi.index()].locals.clone(),
            value: Some(value),
            span: written.span,
        });
        for t in &mut p.tys {
            if let Type::Range { lo: start, hi: end } = t
                && *start == lo
                && *end == hi
            {
                *start = guarded;
            }
        }
    }
    p.consts[hi.index()].value = Some(choose(int(0), pred.clone()));
}
