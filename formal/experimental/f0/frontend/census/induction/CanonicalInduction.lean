import CanonicalEngines
import TupleEnumProof

namespace TupleProof
open F0.Canonical

theorem liftCanonical {g m scope c} (bound : Bound g m scope c)
    (proof : ContextSafe c.ctx c.starts) : F0.Canonical.Safe g m scope :=
  (safe_iff bound).mpr (preserveSafe proof)

macro "canonical_tuple " c:term : tactic => `(tactic| (
  apply establishContext (p := (extract ($c).ctx ($c).starts none).get (by decide +kernel))
  · tuple_bridge
  · normalize_program
    constructor <;> tuple_arith))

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
