import Boundary

namespace F0.V11.Boundary
open Sym BranchInduct BranchRegion LocalChoices

/-- Keep unknown domains at the first initial value. Try symbolic integer
fields first and also try preserving them until an exit. Both candidates
must pass exactly the same checks. -/
def record (g : Surface.Graph) (m : String) (v : V) (keep : Bool) : Fam :=
  let f := shape g m v
  match v with
  | .con _ vs =>
    let doms := f.cube.doms.zipWith (fun d a => match d with
      | .any => Dom.fin [a]
      | .int => if keep then .fin [a] else d
      | _ => d) vs
    { f with cube := ⟨doms, []⟩ }
  | _ => f

def accepts (g : Surface.Graph) (m : String) (c : BranchContext) (v : V) : Bool :=
  BranchRegion.plain c && !c.judged.isEmpty &&
    Nat.beq c.judged.length c.older.older.standings.length &&
    c.judged.all (fun j => c.base.starts.all fun w =>
      isTrue (supports c.base j nothing.cube j.form (.val w))) &&
    [false, true].any (fun keep => covers c.base c.judged (record g m v keep))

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
  simp only [accepts, Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨empty, _⟩, _⟩, checks⟩, coverage⟩ := good
  obtain ⟨_, _, cover⟩ := List.any_eq_true.mp coverage
  obtain ⟨safe, answers⟩ := covers_sound cover
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  refine ⟨_, c, bound, older bound empty safe, fun k mem => ?_⟩
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  refine ⟨j, hj, eq, answers j hj, fun w start => ?_⟩
  have yes := isTrue_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks j hj) w start)
  exact supports_sound (ρ := fun _ => default) (s := .val w)
    (nothing_valid (T := fun _ => c.base.prog)).sat safe _ (.start start) yes

end F0.V11.Boundary
