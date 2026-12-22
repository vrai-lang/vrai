import F0Obligations
import Lean.Elab.Tactic.Basic
import Lean.Meta.Reduce
import Lean.Meta.Tactic.Replace

namespace F0
open SourceSem

theorem fromRead (g : Surface.Graph) (model : String) (candidate : Option (List Test)) (loadedOk : (loaded g model).isSome)
    (parsed : (read g model candidate).isSome)
    (bridge : Corresponds ((loaded g model).get loadedOk).val.1
      ((loaded g model).get loadedOk).val.2 ((read g model candidate).get parsed))
    (proof : Obligations ((read g model candidate).get parsed)) : Safe g model :=
  establish ((loaded g model).get loadedOk).property bridge proof

macro "check_dynamics" : tactic =>
  `(tactic| (refine ⟨rfl, fun _ => rfl, ?_⟩
             try simp only [Action.stores, Write.stores]
             repeat' first | exact True.intro | (intro z; rfl) | constructor))

macro "check_bridge" : tactic =>
  `(tactic| exact ⟨by check_dynamics, fun _ => rfl⟩)

-- Normalize the closed reader result only. Reducing the whole goal would
-- unfold integer arithmetic under binders before omega sees it.
open Lean Elab Tactic in
elab "normalize_program" : tactic => liftMetaTactic fun goal => do
  let .app f p ← instantiateMVars (← goal.getType) | throwError "expected a predicate on an extracted program"
  let target := mkApp f (← Meta.reduce p)
  return [← goal.change target]

macro "solve_scalar" : tactic =>
  `(tactic| (
    intros
    try simp only [Action.select] at *
    repeat' split at *
    all_goals simp only [invariant, Test.holds, Write.valid, defined, Write.value,
      and_true, Int.negSucc_eq, Int.ofNat_eq_natCast, minI64, maxI64] at *
    all_goals first | assumption | omega))

macro "prove_closure" : tactic =>
  `(tactic| (
    constructor
    case initial => first | solve_scalar | fail "unresolved initialization"
    case arithmetic => first | solve_scalar | fail "unresolved definedness"
    case preserve => first | solve_scalar | fail "unresolved preservation"))

macro "discharge_scalar" : tactic =>
  `(tactic| (
    normalize_program
    constructor
    case toClosed => prove_closure
    case implies => first | solve_scalar | fail "unresolved implication"))

macro "prove_scalar_with " candidate:term : tactic =>
  `(tactic| (apply fromRead _ _ $candidate (by decide +kernel) (by decide +kernel)
             · check_bridge
             · discharge_scalar))

macro "prove_scalar" : tactic => `(tactic| prove_scalar_with none)

end F0
