import BoundedChoices
import RecordSteps

/-! Source binding for bounded witnesses with simultaneous step obligations. -/
namespace F0.V11.Orders
open Sym BranchInduct BoundedChoices

def accepts (g : Surface.Graph) (m : String) (c : BranchContext) (v : V) : Bool :=
  let r := c.older.older.refined
  r.refined.isEmpty && r.steps.context.constraints.isEmpty && !c.judged.isEmpty &&
    Nat.beq c.judged.length c.older.older.standings.length &&
    c.judged.all (fun j => c.base.starts.all fun w =>
      isTrue (witnesses c.base j nothing.cube (.val w) j.form)) &&
    RecordSteps.covers r.steps c.judged (RecordSteps.record g m v)

def checkSource (g : Surface.Graph) (m : String) : Option (List Occurrence) :=
  match readW g m with
  | .ok c => match c.base.starts with
    | [] => none
    | v :: _ => if accepts g m c v then some (c.judged.map (·.at_)) else none
  | _ => none

theorem certified {g m ks} (ok : checkSource g m = some ks) :
    ∃ scope, SafeW g m scope [] [] ks := by
  unfold checkSource at ok
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rename_i good
  simp only [accepts, Bool.and_eq_true, List.isEmpty_iff] at good
  obtain ⟨⟨⟨⟨⟨empty, free⟩, _⟩, _⟩, checks⟩, cover⟩ := good
  obtain ⟨safe, steps, answers⟩ := RecordSteps.covers_sound cover
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  have past := boundP_of_boundW bound
  have older : SafeP g m c.base.scope [] [] := by
    refine ⟨_, past, ⟨_, boundT_of_boundP past, ?_, by simp⟩, by simp⟩
    apply (RefineContext.safe_nil empty).mpr
    refine ⟨?_, steps⟩
    unfold Context.Safe
    rw [free]
    exact safe
  refine ⟨_, c, bound, older, fun k mem => ?_⟩
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  refine ⟨j, hj, eq, answers j hj, fun w start => ?_⟩
  have yes := isTrue_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks j hj) w start)
  exact witnesses_sound (ρ := fun _ => default) (s := .val w)
    (nothing_valid (T := fun _ => c.base.prog)).sat safe (.start start) _ yes

end F0.V11.Orders
