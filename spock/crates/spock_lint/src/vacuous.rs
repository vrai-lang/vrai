//! Static checks for vacuously constant invariants (`false ==> ...`, `... && false`) and
//! constant `if` conditions (`if false { ... } else { ... }`).

use std::collections::HashSet;

use spock_ir::{BinOp, Expr, ExprKind, Program, UnOp};

use crate::Lint;

/// Emit static `vacuous-invariant` and `constant-branch` findings for `program`.
pub(crate) fn lints(entry: spock_types::Entry<'_>, program: &Program) -> Vec<Lint> {
    let spec = entry.path;
    let mut out = Vec::new();

    // Check declared invariants and inductive invariants for constant truth/falsity.
    let mut checked_invs = HashSet::new();
    for &fid in program.model.invariants.iter().chain(&program.model.inductive) {
        if !checked_invs.insert(fid) {
            continue;
        }
        let f = &program.fns[fid.index()];
        if let Some(constant) = eval_const_bool(program, &f.body, 0) {
            let location = crate::span_location(entry, program, f.span);
            let message = if constant {
                format!(
                    "invariant {} is always true when defined (for example, `false ==> ...`)",
                    f.name
                )
            } else {
                format!(
                    "invariant {} is always false when defined (for example, `... && false`)",
                    f.name
                )
            };
            let fix = if constant {
                format!(
                    "Fix the antecedent or condition in `{}` so it is not trivially true.",
                    f.name
                )
            } else {
                format!(
                    "Fix the conjunct or condition in `{}` so it is not trivially false.",
                    f.name
                )
            };
            out.push(Lint {
                code: "vacuous-invariant",
                severity: "warning",
                class: "soundness",
                message,
                location,
                span: Some(f.span),
                fix,
                verify: format!("spock check {spec} --model {}", program.model.name),
                breaks: vec![],
                measured: None,
            });
        }
    }

    // Follow the same calls and action binds as the symmetry analysis, plus
    // assumptions and inductive clauses that the state search need not execute.
    let extra = program.model.assumptions.iter().chain(&program.model.inductive).copied();
    let (fns, actions) = crate::symmetry::reachable(program, extra);
    let mut reported_spans = HashSet::new();
    let mut visit = |owner: &str, expr: &Expr| {
        if let ExprKind::If { cond, .. } = &expr.kind
            && cond.span.hi > cond.span.lo
            && let Some(b) = eval_const_bool(program, cond, 0)
            && reported_spans.insert(cond.span)
        {
            let dead = if b { "else" } else { "then" };
            out.push(Lint {
                code: "constant-branch",
                severity: "warning",
                class: "spec-bug",
                message: format!(
                    "`if` condition in {owner} is always `{b}` when defined. \
                     The `{dead}` branch is dead."
                ),
                location: crate::span_location(entry, program, cond.span),
                span: Some(cond.span),
                fix: format!(
                    "Check the condition in `{owner}` or simplify the dead `{dead}` branch."
                ),
                verify: format!("spock check {spec} --model {}", program.model.name),
                breaks: vec![],
                measured: None,
            });
        }
    };
    for id in actions {
        let action = &program.actions[id.index()];
        action.body.visit(&mut |e| visit(&action.name, e), &mut |_| {});
    }
    for id in fns {
        let function = &program.fns[id.index()];
        function.body.visit(&mut |e| visit(&function.name, e));
    }
    out
}

fn eval_const_bool(program: &Program, expr: &Expr, depth: u8) -> Option<bool> {
    if depth > 8 {
        return None;
    }
    match &expr.kind {
        ExprKind::Bool(b) => Some(*b),
        ExprKind::Unary(UnOp::Not, inner) => eval_const_bool(program, inner, depth + 1).map(|b| !b),
        ExprKind::Binary(BinOp::And, a, b) => {
            match (eval_const_bool(program, a, depth + 1), eval_const_bool(program, b, depth + 1)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), rhs) => rhs,
                (lhs, Some(true)) => lhs,
                _ => None,
            }
        }
        ExprKind::Binary(BinOp::Or, a, b) => {
            match (eval_const_bool(program, a, depth + 1), eval_const_bool(program, b, depth + 1)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), rhs) => rhs,
                (lhs, Some(false)) => lhs,
                _ => None,
            }
        }
        ExprKind::Binary(BinOp::Implies, a, b) => {
            match (eval_const_bool(program, a, depth + 1), eval_const_bool(program, b, depth + 1)) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), rhs) => rhs,
                _ => None,
            }
        }
        ExprKind::If { cond, then, otherwise } => match eval_const_bool(program, cond, depth + 1) {
            Some(true) => eval_const_bool(program, then, depth + 1),
            Some(false) => eval_const_bool(program, otherwise, depth + 1),
            None => {
                let t = eval_const_bool(program, then, depth + 1);
                let o = eval_const_bool(program, otherwise, depth + 1);
                if t.is_some() && t == o { t } else { None }
            }
        },
        ExprKind::Let { body, .. } => eval_const_bool(program, body, depth + 1),
        ExprKind::Quant { exists: false, body, .. } => {
            if eval_const_bool(program, body, depth + 1) == Some(true) { Some(true) } else { None }
        }
        ExprKind::Call(fid, _) => {
            let f = &program.fns[fid.index()];
            if f.recursive {
                return None;
            }
            eval_const_bool(program, &f.body, depth + 1)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::{LintOptions, lint_with_root};

    #[test]
    fn flags_vacuous_invariants_and_constant_branches() {
        let src = r#"
struct State {
    i: 0..=7,
    b: 0..=1,
}

fn k_bit31(i: Int) -> Int {
    if false { 0 } else { 1 }
}

impl State {
    action init() -> State {
        State { i: 0, b: k_bit31(0) }
    }

    action next(self) -> State {
        let ni = if self.i < 7 { self.i + 1 } else { 0 };
        State { i: ni, b: k_bit31(ni) }
    }

    fn low_four_clear(self) -> Bool {
        false ==> self.b == 0
    }

    fn broken_type_ok(self) -> Bool {
        self.i in 0..=7 && false
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::low_four_clear, State::broken_type_ok];
}
"#;
        let program = spock_types::load_all("test.spock", src, Some("m")).expect("spec loads");
        let report = lint_with_root(
            "test.spock",
            src,
            &program,
            &LintOptions { no_search: true, ..Default::default() },
            None,
            true,
        );
        let codes: Vec<&str> = report.lints.iter().map(|l| l.code).collect();
        assert_eq!(
            codes.iter().filter(|&&c| c == "vacuous-invariant").count(),
            2,
            "expected both vacuous true and statically false invariants flagged: {codes:?}"
        );
        assert!(
            codes.contains(&"constant-branch"),
            "expected `if false` flagged as constant-branch: {codes:?}"
        );
    }
}
