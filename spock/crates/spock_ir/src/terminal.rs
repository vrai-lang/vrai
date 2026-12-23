//! Experimental F0029 lowering before execution. Only a root choice of
//! identity-returning self calls to leaf actions is representable. No
//! continuation, result expression or executable callback travels here.

#[cfg(feature = "experimental-terminal-actions")]
use crate::ExprKind;
use crate::{
    Action, ActionId, Domain, Invalid, LocalId, Program, Span, Step, Ty, Type, TypeDefKind,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Invocation {
    pub target: ActionId,
    pub call: Span,
    pub receiver: Span,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub argument: Option<Span>,
}

fn unsupported(span: Span) -> Invalid {
    Invalid { span, message: "unsupported terminal self invocation".into() }
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.lo <= inner.lo && inner.lo < inner.hi && inner.hi <= outer.hi
}

const EXPANSION_LIMIT: usize = 65_536;

fn choice<'a>(p: &Program, next: &'a Action) -> Result<(&'a [Step], Option<Ty>), Invalid> {
    let bad = || unsupported(next.span);
    let (body, key) = match &next.body {
        Step::OneOf { local: LocalId(1), domain: Domain::Type(ty), then }
            if next.locals.get(1).is_some_and(|l| l.ty == *ty)
                && matches!(p.tys.get(ty.index()), Some(Type::Def(id))
                    if matches!(p.types.get(id.index()).map(|d| &d.kind),
                        Some(TypeDefKind::Atoms(xs)) if !xs.is_empty())) =>
        {
            (then.as_ref(), Some(*ty))
        }
        body => (body, None),
    };
    let Step::Any(arms) = body else { return Err(bad()) };
    if arms.is_empty()
        || arms.len() > 128
        || next.locals.len() != arms.len() + 1 + usize::from(key.is_some())
    {
        return Err(bad());
    }
    Ok((arms, key))
}

fn guarded(step: &Step) -> bool {
    matches!(step, Step::If { then, otherwise, .. }
        if matches!(then.as_ref(), Step::Yield(_)) && matches!(otherwise.as_ref(), Step::Stop))
}

impl Program {
    fn terminal_helper(
        &self,
        next: &Action,
        index: usize,
        key: Option<Ty>,
        site: &Invocation,
        remaining: &mut usize,
    ) -> Result<&Action, Invalid> {
        let bad = || unsupported(site.call);
        let helper = self.actions.get(site.target.index()).ok_or_else(bad)?;
        let receiver = next.locals.first().ok_or_else(bad)?;
        let result = next.locals.get(index + 1 + usize::from(key.is_some())).ok_or_else(bad)?;
        let param = match (helper.locals.as_slice(), key, site.argument) {
            ([param], None, None) => param,
            ([param, arg], Some(ty), Some(span))
                if arg.ty == ty
                    && contains(site.call, span)
                    && span.lo > site.receiver.hi
                    && span.hi < site.call.hi
                    && (guarded(&helper.body)
                        || matches!(&helper.body, Step::Any(bs)
                        if bs.len() >= 2 && bs.iter().all(guarded))) =>
            {
                param
            }
            _ => return Err(bad()),
        };
        if site.target == self.model.next
            || site.target == self.model.init
            || next.params != 1
            || helper.params as usize != helper.locals.len()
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
        self.expand_terminal(false)
    }

    /// Opt-in only. The key occupies the same slot in both frames. No substitution,
    /// re-evaluation of a computed argument, or quantifier distribution is allowed.
    #[cfg(feature = "experimental-terminal-actions")]
    pub fn quantified_terminal_choice(&self) -> Result<Self, Invalid> {
        self.expand_terminal(true)
    }

    /// Restore a serialized quantified expansion against this original compiler input.
    /// Ordinary validation cannot distinguish a stripped expansion from plain IR,
    /// or recover the exact argument span. Execute only the checked return value.
    #[cfg(feature = "experimental-terminal-actions")]
    pub fn restore_quantified_terminal(&self, mut restored: Self) -> Result<Self, Invalid> {
        restored.validate()?;
        let expected = self.quantified_terminal_choice()?;
        // This derived cache is skipped by serde. Only trust its recomputed value.
        restored.total_actions.clone_from(&expected.total_actions);
        if restored != expected {
            return Err(Invalid {
                span: self.model.span,
                message: "restored quantified expansion differs from original lowering".into(),
            });
        }
        Ok(restored)
    }

    #[cfg(feature = "experimental-terminal-actions")]
    fn expand_terminal(&self, quantified: bool) -> Result<Self, Invalid> {
        self.validate()?;
        let next = self
            .actions
            .get(self.model.next.index())
            .ok_or_else(|| unsupported(Span::default()))?;
        let bad = || unsupported(next.span);
        let (arms, key) = choice(self, next)?;
        if !self.terminal_calls.is_empty() || key.is_some() != quantified {
            return Err(bad());
        }
        let mut calls = Vec::with_capacity(arms.len());
        let mut expansion = Vec::with_capacity(arms.len());
        let mut remaining = EXPANSION_LIMIT;
        for (index, arm) in arms.iter().enumerate() {
            let Step::Bind { local, action, args, then } = arm else { return Err(bad()) };
            let (arg, argument) = match (args.as_slice(), key) {
                ([arg], None) => (arg, None),
                ([arg, k], Some(ty)) if k.ty == ty && k.kind == ExprKind::Local(LocalId(1)) => {
                    (arg, Some(k.span))
                }
                _ => return Err(bad()),
            };
            let Step::Yield(out) = then.as_ref() else { return Err(bad()) };
            if local.index() != index + 1 + usize::from(quantified)
                || arg.kind != ExprKind::Local(LocalId(0))
                || out.kind != ExprKind::Local(*local)
                || arg.ty != out.ty
                || out.ty != next.locals.get(local.index()).ok_or_else(bad)?.ty
            {
                return Err(bad());
            }
            let site = Invocation { target: *action, call: out.span, receiver: arg.span, argument };
            let helper = self.terminal_helper(next, index, key, &site, &mut remaining)?;
            expansion.push(helper.body.clone());
            calls.push(site);
        }
        let mut result = self.clone();
        result.actions.get_mut(self.model.next.index()).ok_or_else(bad)?.body = match key {
            None => Step::Any(expansion),
            Some(ty) => Step::OneOf {
                local: LocalId(1),
                domain: Domain::Type(ty),
                then: Box::new(Step::Any(expansion)),
            },
        };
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
        let (arms, key) = choice(self, next)?;
        if arms.len() != self.terminal_calls.len()
            || self.actions.iter().any(|a| a.body.nodes().any(|s| matches!(s, Step::Bind { .. })))
        {
            return Err(unsupported(next.span));
        }
        let mut remaining = EXPANSION_LIMIT;
        for (index, (site, body)) in self.terminal_calls.iter().zip(arms).enumerate() {
            if self.terminal_helper(next, index, key, site, &mut remaining)?.body != *body {
                return Err(unsupported(site.call));
            }
        }
        Ok(())
    }
}
