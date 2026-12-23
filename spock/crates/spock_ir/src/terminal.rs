//! Experimental F0029 lowering before execution. Only a root choice of
//! identity-returning self calls to leaf actions is representable. No
//! continuation, result expression or executable callback travels here.

use crate::{Action, ActionId, Invalid, Program, Span, Step, Type};
#[cfg(feature = "experimental-terminal-actions")]
use crate::{ExprKind, LocalId};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Invocation {
    pub target: ActionId,
    pub call: Span,
    pub receiver: Span,
}

fn unsupported(span: Span) -> Invalid {
    Invalid { span, message: "unsupported terminal self invocation".into() }
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.lo <= inner.lo && inner.lo < inner.hi && inner.hi <= outer.hi
}

const EXPANSION_LIMIT: usize = 65_536;

impl Program {
    fn terminal_helper(
        &self,
        next: &Action,
        index: usize,
        site: &Invocation,
        remaining: &mut usize,
    ) -> Result<&Action, Invalid> {
        let bad = || unsupported(site.call);
        let helper = self.actions.get(site.target.index()).ok_or_else(bad)?;
        let receiver = next.locals.first().ok_or_else(bad)?;
        let result = next.locals.get(index + 1).ok_or_else(bad)?;
        let [param] = helper.locals.as_slice() else { return Err(bad()) };
        if site.target == self.model.next
            || site.target == self.model.init
            || next.params != 1
            || helper.params != 1
            || next.op.is_some()
            || helper.op.is_some()
            || receiver.name != "self"
            || param.name != "self"
            || param.ty != receiver.ty
            || self.tys.get(receiver.ty.index()) != Some(&Type::Def(self.state))
            || result.ty != receiver.ty
            || result.name != "(step)"
            || result.span != site.call
            || !contains(next.span, site.call)
            || !contains(site.call, site.receiver)
            || site.receiver.lo != site.call.lo
            || site.receiver.hi.checked_sub(site.receiver.lo) != Some(4)
            || helper.body.nodes().any(|s| matches!(s, Step::Bind { .. }))
        {
            return Err(bad());
        }
        // Charge every occurrence before cloning or accepting a restored arm.
        let mut nodes = helper.body.nodes().count();
        helper.body.visit(&mut |_| nodes = nodes.saturating_add(1), &mut |_| {});
        *remaining = remaining.checked_sub(nodes).ok_or_else(bad)?;
        Ok(helper)
    }

    /// Caller retains the original program on every refusal. Validation and
    /// metadata recomputation precede use as a new, distinct compiler input.
    #[cfg(feature = "experimental-terminal-actions")]
    pub fn terminal_choice(&self) -> Result<Self, Invalid> {
        self.validate()?;
        let next = self
            .actions
            .get(self.model.next.index())
            .ok_or_else(|| unsupported(Span::default()))?;
        let bad = || unsupported(next.span);
        let Step::Any(arms) = &next.body else { return Err(bad()) };
        if !self.terminal_calls.is_empty()
            || arms.is_empty()
            || arms.len() > 128
            || next.locals.len() != arms.len() + 1
        {
            return Err(bad());
        }
        let mut calls = Vec::with_capacity(arms.len());
        let mut expansion = Vec::with_capacity(arms.len());
        let mut remaining = EXPANSION_LIMIT;
        for (index, arm) in arms.iter().enumerate() {
            let Step::Bind { local, action, args, then } = arm else { return Err(bad()) };
            let [arg] = args.as_slice() else { return Err(bad()) };
            let Step::Yield(out) = then.as_ref() else { return Err(bad()) };
            if local.index() != index + 1
                || arg.kind != ExprKind::Local(LocalId(0))
                || out.kind != ExprKind::Local(*local)
                || arg.ty != out.ty
                || out.ty != next.locals.get(index + 1).ok_or_else(bad)?.ty
            {
                return Err(bad());
            }
            let site = Invocation { target: *action, call: out.span, receiver: arg.span };
            let helper = self.terminal_helper(next, index, &site, &mut remaining)?;
            expansion.push(helper.body.clone());
            calls.push(site);
        }
        let mut result = self.clone();
        result.actions.get_mut(self.model.next.index()).ok_or_else(bad)?.body =
            Step::Any(expansion);
        result.terminal_calls = calls;
        result.total_actions = result.compute_total_actions();
        result.validate()?;
        Ok(result)
    }

    pub(crate) fn validate_terminal_calls(&self) -> Result<(), Invalid> {
        if self.terminal_calls.is_empty() {
            return Ok(());
        }
        if !cfg!(feature = "experimental-terminal-actions") {
            return Err(unsupported(Span::default()));
        }
        let next = self
            .actions
            .get(self.model.next.index())
            .ok_or_else(|| unsupported(Span::default()))?;
        let Step::Any(arms) = &next.body else { return Err(unsupported(next.span)) };
        if arms.len() != self.terminal_calls.len()
            || arms.len() > 128
            || next.locals.len() != arms.len() + 1
            || self.actions.iter().any(|a| a.body.nodes().any(|s| matches!(s, Step::Bind { .. })))
        {
            return Err(unsupported(next.span));
        }
        let mut remaining = EXPANSION_LIMIT;
        for (index, (site, body)) in self.terminal_calls.iter().zip(arms).enumerate() {
            if self.terminal_helper(next, index, site, &mut remaining)?.body != *body {
                return Err(unsupported(site.call));
            }
        }
        Ok(())
    }
}
