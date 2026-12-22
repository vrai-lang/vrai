import F0Obligations
import Lean.Elab.Tactic.Basic
import Lean.Meta.Reduce
import Lean.Meta.Tactic.Replace

namespace F0
open SourceSem

theorem fromRead (g : Surface.Graph) (loadedOk : (loaded g).isSome)
    (parsed : (read g).isSome)
    (bridge : Corresponds ((loaded g).get loadedOk).val.1
      ((loaded g).get loadedOk).val.2 ((read g).get parsed))
    (proof : Obligations ((read g).get parsed)) : Safe g "probe" :=
  establish ((loaded g).get loadedOk).property bridge proof

macro "check_dynamics" : tactic =>
  `(tactic| (constructor <;> first | rfl | (intro x; rfl) | exact True.intro))

macro "check_bridge" : tactic =>
  `(tactic| exact ⟨by check_dynamics, fun _ => rfl⟩)

-- Normalize the closed reader result only. Reducing the whole goal would
-- unfold integer arithmetic under binders before omega sees it.
open Lean Elab Tactic in
elab "normalize_program" : tactic => liftMetaTactic fun goal => do
  let .app f p ← instantiateMVars (← goal.getType) | throwError "expected a predicate on an extracted program"
  let target := mkApp f (← Meta.reduce p)
  return [← goal.change target]

macro "discharge_scalar" : tactic =>
  `(tactic| (
    normalize_program
    constructor <;>
    simp only [DefinedOn, Preserves, invariant, Test.holds, defined, Write.value,
      and_true, Int.ofNat_eq_natCast, minI64, maxI64] <;> intros
    case initial => first | omega | fail "unresolved initialization"
    case yesDefined => first | omega | fail "unresolved then-branch definedness"
    case noDefined => first | omega | fail "unresolved else-branch definedness"
    case yesPreserved => first | omega | fail "unresolved then-branch preservation"
    case noPreserved => first | omega | fail "unresolved else-branch preservation"))

macro "prove_scalar" : tactic =>
  `(tactic| (apply fromRead _ (by decide +kernel) (by decide +kernel)
             · check_bridge
             · discharge_scalar))

end F0
