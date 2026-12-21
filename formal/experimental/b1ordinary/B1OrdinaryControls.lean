import B1OrdinaryDie
import B1OrdinaryMeter
import B1OrdinaryRotor

namespace B1.V1.Scheduled.OrdinaryTests
open Sample
open scoped B1.OrdinaryProof

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000

-- The second wrapper read still refers to the original VM graph and call.
theorem sameInput : repeatedRead.packet.graph = die.graph ∧
    repeatedRead.packet.call = call die :=
  ⟨by kernel_rfl, by kernel_rfl⟩

-- A real checker refusal, independent of whether a tactic can find a proof.
theorem crossed : ¬ Ordinary front.graph orbitCall := by
  have rejected :
      (Surface.Check.checkModel front.graph orbitCall.model false).toOption.isSome = false := by
    cbv
  rintro ⟨st,ok⟩
  rw [ok] at rejected
  contradiction

-- Exercise the same sufficient condition against a cycle and a duplicate
-- queue entry. The bounded worklist needs a final pop of the empty queue.
theorem cycle : ¬ B1Feas.Clear
    ((({} : B1Feas.Refs).insert "a" ["b"]).insert "b" ["a"]) := by
  intro h
  have atA := h "a"
  simp only [Std.HashMap.getD_insert, Std.HashMap.getD_empty, beq_iff_eq] at atA
  revert atA
  decide +kernel

theorem duplicates :
    B1Feas.finish (fun _ => []) "a" 2 [] ["b","b"] = none ∧
    B1Feas.finish (fun _ => []) "a" 3 [] ["b","b"] = some ["b"] := by
  decide +kernel

-- Test-only comparison against the source-only preflight. The ordered
-- options are retained here even though Ordinary uses just the selector.
#eval do
  for (dir,c) in [("die_hard",repeatedRead.packet.call),("front",call front),
      ("orbit",orbitCall)] do
    let read := fun file => do
      IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"captures/{dir}/{file}.json"))
    let expected ← IO.ofExcept ((← read "layout").getObjVal? "source")
    let actual := Lean.Json.mkObj [("graph",← read "graph"), ("model",Lean.toJson c.model),
      ("options",Lean.toJson c.options)]
    unless expected == actual do throw (IO.userError s!"changed original input for {dir}")

#print axioms sameInput
#print axioms crossed
#print axioms cycle
#print axioms duplicates
end B1.V1.Scheduled.OrdinaryTests
