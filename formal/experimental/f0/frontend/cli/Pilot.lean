import SourceAdapters
import PilotData
import Report

/-! Symbolic rules. They prove the v1.0.1 statement for a model whose v1.1
replay would be slow or endless. -/
namespace Pilot
open F0.Canonical Frontend SourceDraft SourceSem

def scope (xs : List Setting) : Scope :=
  match xs with
  | [] => .Full
  | x :: xs => .Projected x xs

/-- A rule with its untrusted plan. -/
inductive Strategy where
  | tuple (p : TupleProof.Program)
  | map (p : TupleProof.FiniteMap.Plan)
  | dispatch (p : TupleProof.Dispatch.Plan)
  | scatter
  | timer

def Strategy.name : Strategy → String
  | .tuple _ => "tuple"
  | .map _ => "map"
  | .dispatch _ => "dispatch"
  | .scatter => "scatter"
  | .timer => "timer"

/-- Rules that beat replay even when the closure is finite. -/
def fast (c : Context) : Option Strategy :=
  if (TupleProof.Scatter.select c).isSome then some .scatter else
  if (TupleProof.Timer.select c).isSome then some .timer else none

def strategy (c : Context) : Option Strategy :=
  fast c <|> match TupleProof.selectContext c.ctx c.starts with
  | some (.tuple p) => some (.tuple p)
  | some (.finiteMap p) => some (.map p)
  | some (.dispatch p none) => some (.dispatch p)
  | _ => none

/-- Total, so one evaluation of the reader inside the final theorem can
    justify both the context and every fact about it. -/
def contextOf (g : Surface.Graph) (m : String) : Context := (read g m).toOption.getD default

theorem bound {g m} (ok : (read g m).toOption.isSome = true) :
    Bound g m (contextOf g m).coverage (contextOf g m) := by
  refine ⟨?_,rfl⟩
  unfold contextOf
  cases h : read g m with
  | ok c => rfl
  | error => rw [h] at ok; cases ok

theorem scope_exact (xs) : (scope xs).omitted = xs := by
  cases xs <;> rfl

theorem projected {xs} (h : xs.isEmpty = false) {p : Prop} (full : scope xs = .Full) : p := by
  cases xs <;> contradiction

theorem started {c : Context} (h : c.starts.isEmpty = false) : c.starts ≠ [] := by
  intro e; rw [e] at h; cases h

def select : IO Context := do
  let .ok c := read (← Report.input) (← Report.model) | throw (IO.userError "unsupported")
  return c

open Lean.Elab.Tactic in
elab "proveScope" : tactic => do
  if (omitted (← select).plan).isEmpty then
    evalTactic (← `(tactic| (intro _; exact ⟨by kernel_eq,by kernel_eq,by kernel_eq⟩)))
  else evalTactic (← `(tactic| exact projected (by kernel_eq)))

macro "prove_scatter " c:ident b:ident : tactic => `(tactic| (
  have hit : (TupleProof.Scatter.proposeLayout $c).isSome = true := by kernel_eq
  apply TupleProof.Scatter.establish (l := (TupleProof.Scatter.proposeLayout $c).get hit) $b
  scatter_kernel $c ((TupleProof.Scatter.proposeLayout $c).get hit)))

macro "prove_timer " c:ident b:ident : tactic => `(tactic| (
  have hit : (TupleProof.Timer.proposeLayout $c).isSome = true := by kernel_eq
  apply TupleProof.Timer.establish (l := (TupleProof.Timer.proposeLayout $c).get hit) $b
  timer_kernel))

-- Each plan is a literal. The kernel compares it with the open source
-- equations, so a wrong or tampered plan cannot produce a theorem.
open Lean Lean.Elab.Tactic in
elab "proveSelected " c:ident b:ident : tactic => do
  let quoted {α} [ToExpr α] (a : α) := Lean.Elab.Term.exprToSyntax (toExpr a)
  let some s := strategy (← select) | throwError "no symbolic rule"
  match s with
  | .tuple p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.establishContext (p := $p)
      · tuple_kernel
      · constructor <;> tuple_arith)))
  | .map p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.FiniteMap.establishContext $p (by kernel_eq) (by kernel_eq) (by kernel_eq)
      · unfold TupleProof.FiniteMap.Plan.source
        repeat' intro
        exact ⟨by kernel_eq,by kernel_eq⟩
      · kernel_eq)))
  | .dispatch p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.Dispatch.establishContext (p := $p)
      · intro x; exact ⟨by kernel_eq,by kernel_eq⟩
      · kernel_eq)))
  | .scatter => evalTactic (← `(tactic| prove_scatter $c $b))
  | .timer => evalTactic (← `(tactic| prove_timer $c $b))

end Pilot
