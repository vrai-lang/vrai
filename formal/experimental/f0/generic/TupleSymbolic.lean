import TupleDischarge
import TupleScatterProof
import TupleTimerProof

/-! Selection and kernel-only bridges for the scatter and timer rules.
    A selection is a hint. It never replaces an equation of the bridge. -/

/-- Close `a = b` with `Eq.refl a` and leave the evaluation to the kernel's
    one check of the enclosing theorem. A false equation fails there.
    Pipeline.SymEval has the same tactic, outside this import graph. -/
elab "kernel_eq" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_,a,_) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

namespace TupleProof
open SourceSem F0.Canonical

namespace Scatter

-- One publish and one gather per key, ending in the terminal stutter. The
-- first two rows violate the invariant. They expose a weakened request.
def tour (l : Layout) : List Row :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 1⟩ :: ⟨fun _ => 0,fun _ => 0,fun _ => 2⟩ :: (l.keys.foldl (fun (r,rs) i =>
    let p := publish r i
    let q := gather l p i
    (q,q::p::rs)) (emptyRow,[emptyRow])).2

/-- Compare the hint with the source on sample rows. A lookalike layout
    must go to the finite engine, not to a bridge that cannot close. -/
def select (c : Context) : Option Layout := do
  let l ← proposeLayout c
  guard ((tour l).all fun r => decide (step c.ctx (l.row r) = batch l c.ctx r) &&
    decide (checks c (declarations c) (l.row r) = [progress l r,assertion l r]))
  return l

-- The kernel compares this span at every row, not only at the start.
def gapSpan (c : Context) (l : Layout) : Surface.Span :=
  match generated c.ctx.frame (l.row emptyRow) with
  | .gap (.construct _ s) => s
  | _ => default

end Scatter

namespace Timer

def select (c : Context) : Option Layout := do
  let l ← proposeLayout c
  guard ([1,l.last].all fun h => [0,(l.horizon : Int)].all fun t => [0,l.cap].all fun a =>
    decide (step c.ctx (l.row h t a) = batch l c.ctx h t a) &&
    decide (preds c.ctx (l.row h t a) = bounds l h t))
  return l

end Timer
end TupleProof

-- The equations of `tuple_bridge`, `scatter_bridge` and `timer_bridge`,
-- without a separate evaluation in the elaborator.
macro "tuple_kernel" : tactic => `(tactic| (
  refine ⟨by kernel_eq,by kernel_eq,by kernel_eq,?_⟩
  simp only [List.length_cons,List.length_nil,TupleProof.All]
  intros
  refine ⟨by kernel_eq,by kernel_eq,?_⟩
  tuple_stores))

macro "scatter_kernel " c:term:max l:term:max : tactic => `(tactic| (
  constructor
  · kernel_eq
  · exact of_decide_eq_true (by kernel_eq)
  · kernel_eq
  · kernel_eq
  · intro r; exact ⟨TupleProof.Scatter.gapSpan $c $l,by kernel_eq⟩
  · intro r; kernel_eq
  · intro r; kernel_eq
  · intro r; kernel_eq
  · kernel_eq))

macro "timer_kernel" : tactic => `(tactic| (
  constructor
  · kernel_eq
  · intros; kernel_eq
  · intros; kernel_eq
  · intros; kernel_eq
  · exact of_decide_eq_true (by kernel_eq)))
