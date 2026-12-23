import CanonicalEngines
import TupleEnumProof

namespace TupleProof
open F0.Canonical

theorem liftCanonical {g m scope c} (bound : Bound g m scope c)
    (proof : ContextSafe c.ctx c.starts) : F0.Canonical.Safe g m scope :=
  (safe_iff bound).mpr (preserveSafe proof)

-- Compute the hint once. The kernel still checks the open source bridge
-- and every arithmetic obligation against this very same program.
open Lean Elab Term in
elab "tupleCandidate% " t:term : term <= expectedType => do
  let e ← elabTermEnsuringType t expectedType
  Meta.reduce (← instantiateMVars e)

macro "canonical_tuple " c:term : tactic => `(tactic| (
  apply establishContext (p := tupleCandidate% ((extract ($c).ctx ($c).starts none).get (by decide +kernel)))
  · tuple_bridge
  · constructor <;> tuple_arith))

macro "canonical_map " c:term : tactic => `(tactic| (
  apply FiniteMap.establishContext
    ((FiniteMap.plan ($c).ctx ($c).starts).get (by decide +kernel)) rfl rfl rfl
  · map_source
  · rfl))

macro "canonical_dispatch " c:term : tactic => `(tactic| (
  apply Dispatch.establishContext
    (p := ((Dispatch.extract ($c).ctx).get (by decide +kernel)).1)
  · intro x; exact ⟨rfl,rfl⟩
  · rfl))

end TupleProof
