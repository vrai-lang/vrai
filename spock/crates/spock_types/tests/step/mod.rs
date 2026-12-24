//! Runs the few lowered forms the parity controls use, so that they assert what a step does and not
//! how it was lowered. Anything else panics. The engine and Lean run the same sources in
//! `formal/experimental/f0/frontend/v11/controls/imports`.
use spock_ir::{
    ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, PathStep, Pattern, Program, Step, UnOp,
};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Int(i64),
    /// A struct or a tuple (always 0), or a constructor by index, with its parts in order.
    Parts(u32, Vec<Value>),
    Set(BTreeSet<Value>),
}

/// An evaluation error, such as a division by zero. It is an answer, unlike a panic.
#[derive(Debug, PartialEq, Eq)]
pub struct Fault;

type Run<T> = Result<T, Fault>;

pub fn int(n: i64) -> Value {
    Value::Int(n)
}

pub fn parts(items: impl IntoIterator<Item = Value>) -> Value {
    Value::Parts(0, items.into_iter().collect())
}

pub fn part(value: &Value, i: usize) -> &Value {
    let Value::Parts(_, items) = value else { panic!("no parts in {value:?}") };
    &items[i]
}

#[derive(Clone)]
struct Frame(Vec<Option<Value>>);

impl Frame {
    fn new(args: Vec<Value>, params: u32, locals: usize) -> Self {
        assert_eq!(args.len(), params as usize, "arguments");
        let mut frame: Vec<_> = args.into_iter().map(Some).collect();
        frame.resize(locals, None);
        Frame(frame)
    }

    fn matches(&mut self, pattern: &Pattern, value: &Value) -> bool {
        match (pattern, value) {
            (Pattern::Wild, _) => true,
            (Pattern::Bind(local), _) => {
                self.0[local.index()] = Some(value.clone());
                true
            }
            (Pattern::Bool(a), Value::Bool(b)) => a == b,
            (Pattern::Int(a), Value::Int(b)) => a == b,
            (Pattern::Ctor(_, i, ps), Value::Parts(j, vs)) => i == j && self.all(ps, vs),
            (Pattern::Struct(_, ps) | Pattern::Tuple(ps), Value::Parts(_, vs)) => self.all(ps, vs),
            (Pattern::Or(ps), _) => ps.iter().any(|p| self.matches(p, value)),
            _ => panic!("{pattern:?} against {value:?}"),
        }
    }

    fn all(&mut self, patterns: &[Pattern], values: &[Value]) -> bool {
        assert_eq!(patterns.len(), values.len(), "payload");
        patterns.iter().zip(values).all(|(p, v)| self.matches(p, v))
    }
}

pub fn call(p: &Program, id: FnId, args: Vec<Value>) -> Run<Value> {
    let f = &p.fns[id.index()];
    expr(p, &mut Frame::new(args, f.params, f.locals.len()), &f.body)
}

/// Every successor of an action. A fault on any path is the answer, as in the engine.
pub fn successors(p: &Program, id: ActionId, args: Vec<Value>) -> Run<Vec<Value>> {
    let a = &p.actions[id.index()];
    step(p, &mut Frame::new(args, a.params, a.locals.len()), &a.body)
}

/// Every state the model reaches.
pub fn reachable(p: &Program) -> Run<BTreeSet<Value>> {
    let mut seen = BTreeSet::new();
    let mut todo = successors(p, p.model.init, vec![])?;
    while let Some(state) = todo.pop() {
        if seen.insert(state.clone()) {
            assert!(seen.len() < 10_000, "not a finite control");
            todo.extend(successors(p, p.model.next, vec![state])?);
        }
    }
    Ok(seen)
}

fn step(p: &Program, frame: &mut Frame, s: &Step) -> Run<Vec<Value>> {
    match s {
        Step::Yield(e) => Ok(vec![expr(p, frame, e)?]),
        Step::Stop => Ok(vec![]),
        Step::Let { local, value, then } => {
            frame.0[local.index()] = Some(expr(p, frame, value)?);
            step(p, frame, then)
        }
        Step::OneOf { local, domain: Domain::Set(set), then } => {
            let Value::Set(items) = expr(p, frame, set)? else { panic!("expected a set") };
            branches(items, |item| {
                let mut frame = frame.clone();
                frame.0[local.index()] = Some(item);
                step(p, &mut frame, then)
            })
        }
        Step::Any(arms) => branches(arms, |arm| step(p, &mut frame.clone(), arm)),
        Step::If { cond, then, otherwise } => {
            let taken = if truth(p, frame, cond)? { then } else { otherwise };
            step(p, frame, taken)
        }
        Step::Match { scrutinee, arms } => {
            let value = expr(p, frame, scrutinee)?;
            let (_, then) = arms.iter().find(|(q, _)| frame.matches(q, &value)).expect("an arm");
            step(p, frame, then)
        }
        Step::Bind { local, action, args, then } => {
            let args = exprs(p, frame, args)?;
            branches(successors(p, *action, args)?, |state| {
                let mut frame = frame.clone();
                frame.0[local.index()] = Some(state);
                step(p, &mut frame, then)
            })
        }
        other => panic!("no control uses {other:?}"),
    }
}

fn branches<T>(
    items: impl IntoIterator<Item = T>,
    mut run: impl FnMut(T) -> Run<Vec<Value>>,
) -> Run<Vec<Value>> {
    let mut out = Vec::new();
    for item in items {
        out.extend(run(item)?);
    }
    Ok(out)
}

fn exprs(p: &Program, frame: &mut Frame, es: &[Expr]) -> Run<Vec<Value>> {
    es.iter().map(|e| expr(p, frame, e)).collect()
}

fn truth(p: &Program, frame: &mut Frame, e: &Expr) -> Run<bool> {
    let Value::Bool(b) = expr(p, frame, e)? else { panic!("expected a Bool") };
    Ok(b)
}

fn number(p: &Program, frame: &mut Frame, e: &Expr) -> Run<i64> {
    let Value::Int(n) = expr(p, frame, e)? else { panic!("expected an Int") };
    Ok(n)
}

fn expr(p: &Program, frame: &mut Frame, e: &Expr) -> Run<Value> {
    Ok(match &e.kind {
        ExprKind::Bool(b) => Value::Bool(*b),
        ExprKind::Int(n) => Value::Int(*n),
        ExprKind::Local(local) => frame.0[local.index()].clone().expect("a bound local"),
        ExprKind::Field(of, i) | ExprKind::Component(of, i) => {
            part(&expr(p, frame, of)?, *i as usize).clone()
        }
        ExprKind::Struct(_, items) | ExprKind::Tuple(items) => parts(exprs(p, frame, items)?),
        ExprKind::Ctor(_, i, items) => Value::Parts(*i, exprs(p, frame, items)?),
        ExprKind::Call(id, args) => {
            let args = exprs(p, frame, args)?;
            call(p, *id, args)?
        }
        ExprKind::Let { local, value, body } => {
            frame.0[local.index()] = Some(expr(p, frame, value)?);
            expr(p, frame, body)?
        }
        ExprKind::If { cond, then, otherwise } => {
            let taken = if truth(p, frame, cond)? { then } else { otherwise };
            expr(p, frame, taken)?
        }
        ExprKind::Match { scrutinee, arms } => {
            let value = expr(p, frame, scrutinee)?;
            let (_, body) = arms.iter().find(|(q, _)| frame.matches(q, &value)).expect("an arm");
            expr(p, frame, body)?
        }
        ExprKind::Update { base, updates } => {
            let mut out = expr(p, frame, base)?;
            for (path, value) in updates {
                let value = expr(p, frame, value)?;
                let mut at = &mut out;
                for s in path {
                    let (PathStep::Field(i) | PathStep::Component(i)) = s else {
                        panic!("no control uses {s:?}")
                    };
                    let Value::Parts(_, items) = at else { panic!("expected parts") };
                    at = &mut items[*i as usize];
                }
                *at = value;
            }
            out
        }
        ExprKind::Builtin(Builtin::RangeSet, args) => {
            let [lo, hi] = args.as_slice() else { panic!("a range has two ends") };
            let (lo, hi) = (number(p, frame, lo)?, number(p, frame, hi)?);
            Value::Set((lo..=hi).map(Value::Int).collect())
        }
        ExprKind::Unary(UnOp::Not, a) => Value::Bool(!truth(p, frame, a)?),
        ExprKind::Unary(UnOp::Neg, a) => Value::Int(-number(p, frame, a)?),
        ExprKind::Binary(BinOp::And, a, b) => {
            Value::Bool(truth(p, frame, a)? && truth(p, frame, b)?)
        }
        ExprKind::Binary(BinOp::Or, a, b) => {
            Value::Bool(truth(p, frame, a)? || truth(p, frame, b)?)
        }
        ExprKind::Binary(BinOp::Eq, a, b) => Value::Bool(expr(p, frame, a)? == expr(p, frame, b)?),
        ExprKind::Binary(op, a, b) => {
            let (a, b) = (number(p, frame, a)?, number(p, frame, b)?);
            match op {
                BinOp::Lt => Value::Bool(a < b),
                BinOp::Le => Value::Bool(a <= b),
                BinOp::Gt => Value::Bool(a > b),
                BinOp::Ge => Value::Bool(a >= b),
                BinOp::Add => Value::Int(a + b),
                BinOp::Sub => Value::Int(a - b),
                BinOp::Mul => Value::Int(a * b),
                BinOp::Div => Value::Int(a.checked_div(b).ok_or(Fault)?),
                _ => panic!("no control uses {op:?}"),
            }
        }
        other => panic!("no control uses {other:?}"),
    })
}
