import ConstraintEval

/-! One state of a constrained model. The canonical answer always stands when
it has one. Only a gap, which is never a verdict, is asked again of v1.1. Lack
of fuel is not retried. -/

namespace F0.Constrained
open Surface SourceSem

abbrev Base := Canonical.Context

def records (c : Base) : Res Eval.Records := Loading.declarations c.plan c.ctx

/-- The raw candidates of `next`. No constraint is consulted here. -/
def transition (c : Base) (v : Val) : Run :=
  match c.transition v with
  | .gap .fuel => .gap .fuel
  | .gap _ => match records c with
    | .ok ds => Eval.body c.ctx ds (some v) c.ctx.frame.next
    | .gap g => .gap g
    | .fault => .gap (.frame "declarations")
  | r => r

def edges (c : Base) (v : Val) : List Val :=
  match transition c v with
  | .done ws _ => dedup ws
  | .gap _ => []

/-- The first mandatory failure, deadlock included, over the raw transition. -/
def diagnostic (c : Base) (v : Val) : Res (Option Failure) :=
  match c.diagnostic v with
  | .gap .fuel => .gap .fuel
  | .gap _ => do
    ExpandedSystem.priority c.ctx (transition c v) (Eval.slots c.ctx (← records c) v)
  | r => r

/-- Every predicate slot at a state, without asking about its successors. The
nonempty faultless result stands in for the step, so neither a deadlock nor a
step fault can appear. -/
def invariants (c : Base) (v : Val) : Res (Option Failure) :=
  let here : Run := .done [v] false
  match ExpandedSystem.priority c.ctx here (preds c.ctx v) with
  | .gap .fuel => .gap .fuel
  | .gap _ => do
    let ds ← records c
    match Canonical.Eval.diagnostic c.ctx ds v here with
    | .gap .fuel => .gap .fuel
    | .gap _ => ExpandedSystem.priority c.ctx here (Eval.slots c.ctx ds v)
    | r => r
  | r => r

/-- A constraint at a state, by the same three evaluators in the same order. The
last one first checks the state it is given. The verdict on that state may come
from an earlier evaluator, which does not. -/
def holds (c : Base) (body : Block) (v : Val) : Res Bool :=
  let env : Env := ⟨[],some v,[]⟩
  let whole := Expr.mk (.block body) (blockSpan body)
  match boolOf (evalBlock budget c.ctx env body) with
  | .gap .fuel => .gap .fuel
  | .gap _ => do
    let ds ← records c
    match boolOf (Canonical.Eval.value c.ctx ds budget env whole) with
    | .gap .fuel => .gap .fuel
    | .gap _ => do
      let _ ← Eval.conform c.ctx ds Eval.typeDepth (Eval.stateType c.ctx) v
      boolOf (Eval.value c.ctx ds budget env whole)
    | r => r
  | r => r

theorem diagnostic_canonical {c : Base} {v f} (h : c.diagnostic v = .ok f) :
    diagnostic c v = .ok f := by
  unfold diagnostic
  rw [h]

theorem transition_canonical {c : Base} {v ws b} (h : c.transition v = .done ws b) :
    transition c v = .done ws b := by
  unfold transition
  rw [h]

/-- A canonical verdict at a state fixes its raw successors too. -/
theorem canonical_step {c : Base} {v f} (h : c.diagnostic v = .ok f) :
    ∃ ws b, c.transition v = .done ws b := by
  cases e : c.transition v with
  | done ws b => exact ⟨ws,b,rfl⟩
  | gap g =>
    exfalso
    unfold Canonical.Context.diagnostic at h
    split at h
    · cases d : Loading.declarations c.plan c.ctx <;>
        simp [d, bind, Res.bind, Canonical.Eval.diagnostic, e, ExpandedSystem.priority] at h
    · have := Canonical.edges_completed (c := c) h
      unfold Canonical.Context.transition at e
      cases s : step c.ctx v with
      | done => simp [s] at e
      | gap => simp [diagnose, s] at h

theorem edges_canonical {c : Base} {v f} (h : c.diagnostic v = .ok f) :
    edges c v = c.edges v := by
  obtain ⟨ws,b,e⟩ := canonical_step h
  simp only [edges, Canonical.Context.edges, transition_canonical e, e]

end F0.Constrained
