import SemCheck
import TupleDischarge
import FieldBoundary

namespace TupleProof
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

def asyncGraph : Surface.Graph := fixture% "interface.json"

#time theorem interface_safe : Safe asyncGraph "three_data" := by prove_tuple

private def input := ((F0.loaded asyncGraph "three_data").get (by decide +kernel)).val
private def program := (read asyncGraph "three_data").get (by decide +kernel)

-- Six starts, one combined range slot, all three choices in source order.
theorem interface_input :
    program.starts = [[0,0,0],[0,1,1],[1,0,0],[1,1,1],[2,0,0],[2,1,1]] ∧
    program.requested = [.generated [.atom "Data" ["d1","d2","d3"],.range 0 1,.range 0 1]] ∧
    program.candidate = program.requested ∧
    program.outputs [0,0,0] = [[0,1,0],[1,1,0],[2,1,0]] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Remove a binder alternative while retaining every start and the original
-- layout. Even if the remaining states satisfy the invariant, the raw step differs.
private def truncated : Program :=
  match program.actions with
  | .any (r :: rs) =>
    { program with actions := .any ({r with yes := .many r.yes.items.tail} :: rs) }
  | _ => program

theorem omitted_member : ¬ Bridge input.1 input.2 truncated := by
  intro d
  have bad : step input.1 (truncated.layout.row [0,0,0]) ≠
      truncated.actions.run truncated.layout input.1 [0,0,0] := by decide +kernel
  exact bad (d.source.use (xs := [0,0,0]) rfl).1

private def wire (d : String) (i : Nat) (r a : Int) :=
  Val.record "State" ["val","rdy","ack"] (.ofList [.atom d i,.int r,.int a])

theorem invalid_atom :
    encodeStarts program.layout [wire "Data" 3 0 0] = none ∧
    encodeStarts program.layout [wire "Other" 0 0 0] = none ∧
    ¬ program.inv [3,0,0] ∧ ¬ program.inv [-1,0,0] := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro h
    have bad : (3 : Int) < 3 := h.2.2.1.1.2
    omega
  · intro h
    have bad : (0 : Int) ≤ -1 := h.2.2.1.1.1
    omega

private def stuck : Surface.Graph := fixture% "stuck.json"
private def tight : Surface.Graph := fixture% "tight.json"

-- Require admission, the exact bridge and a replayed failure at a real
-- start. Neither a refusal nor a tactic timeout can satisfy the test.
private def Rejected (g : Surface.Graph) (v : Val) (f : Failure) :=
  (∃ p c starts, read g "three_data" = some p ∧ load g "three_data" = .ready c starts ∧
    Bridge c starts p ∧ ¬ Obligations p) ∧ Violation g "three_data" [v] f ∧
    checkViolation asyncGraph "three_data" [v] f = false

private theorem reject {g v f}
    (ok : (F0.loaded g "three_data").isSome) (hit : (read g "three_data").isSome)
    (d : Bridge ((F0.loaded g "three_data").get ok).val.1
      ((F0.loaded g "three_data").get ok).val.2 ((read g "three_data").get hit))
    (bad : checkViolation g "three_data" [v] f = true)
    (clean : checkViolation asyncGraph "three_data" [v] f = false) : Rejected g v f := by
  have ready := ((F0.loaded g "three_data").get ok).property
  have failure := checkViolation_sound bad
  refine ⟨⟨_,_,_,(Option.some_get hit).symm,ready,d,?_⟩,failure,clean⟩
  intro obligations
  have safe := establish ready d obligations
  unfold Safe at safe
  unfold Violation at failure
  rw [ready] at safe failure
  have cleanStart := safe v (.start failure.1)
  have found := failure.2.2
  rw [cleanStart] at found
  cases found

theorem broken_guard : Rejected stuck (wire "Data" 0 0 0) .deadlock := by
  exact reject (by decide +kernel) (by decide +kernel) (by tuple_bridge)
    (by decide +kernel) (by decide +kernel)

theorem wrong_bound : Rejected tight (wire "Data" 0 1 1) (.predicateFalse 0) := by
  exact reject (by decide +kernel) (by decide +kernel) (by tuple_bridge)
    (by decide +kernel) (by decide +kernel)

end TupleProof
