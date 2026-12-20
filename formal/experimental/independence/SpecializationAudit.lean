import SpecializationAlias
import SpecializationProduction
import SpecializationGate

/-! Source-based SI-05 gate. The transitive audit includes all the reduction
proofs and the real checker, including both declaration passes. -/
namespace Independence.Selector
open Cases Source

theorem originalRecorded (f : Family) : Recorded (original f) (args f) := by
  intro xs _
  rw [source]
  obtain ⟨s,run,h⟩ := f.recorded xs
  exact ⟨s,run,fun a m => ⟨_,inferred f a,h a m⟩⟩

theorem heldObservations (flag : Bool) (span : Surface.Span)
    {xs ys : List Bool} {a : Bool} (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat)
    (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    let d := held flag span
    observeCode ρ plug ((d.batch mixed).code xs (d.key (mixed a)) fuel) =
    observeCode ρ plug ((d.batch mixed).code ys (d.key (mixed a)) fuel) :=
  congrArg (observeCode ρ plug) ((heldRecorded flag span).stable (fits xs) (fits ys) l r fuel)

open Lean Elab Command in
run_cmd do
  for decl in [``source, ``inferred, ``originalRecorded, ``ofReduction, ``Recorded.stable,
               ``heldRecorded, ``heldObservations, ``collision, ``rejectAlias] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms source
#print axioms inferred
#print axioms originalRecorded
#print axioms ofReduction
#print axioms Recorded.stable
#print axioms heldRecorded
#print axioms heldObservations
#print axioms collision
#print axioms rejectAlias

end Independence.Selector
