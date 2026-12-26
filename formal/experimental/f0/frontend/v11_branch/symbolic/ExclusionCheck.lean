import Exclusion

/-! Check each occurrence independently, including a positive property
next to a refuted one. The two kinds of result use existing statements. -/
namespace F0.V11.Exclusion
open Sym BranchInduct BranchRegion LocalChoices

def fails (p : Program) (f : Fam) (j : JudgedW) : Bool :=
  LocalChoices.total p f j && p.starts.any fun v => refutes p j f v j.form

def results (g : Surface.Graph) (m : String) : Option (List (Occurrence × Bool)) :=
  match readW g m with
  | .ok c => match c.base.starts with
    | [] => none
    | v :: _ =>
      let f := shape g m v
      let yes := LocalChoices.holds c.base f
      let no := fails c.base f
      if BranchRegion.plain c && Nat.beq c.judged.length c.older.older.standings.length &&
        BranchInduct.covers c.base f && c.judged.any no &&
        c.judged.all (fun j => yes j || no j)
      then some (c.judged.map fun j => (j.at_, yes j))
      else none
  | _ => none

theorem certified {g m ks} (ok : results g m = some ks) :
    ∀ k b, (k, b) ∈ ks → if b then ∃ scope, SafeW g m scope [] [] [k]
      else ∃ scope v, ViolationW g m scope k (.start v) := by
  unfold results at ok
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i v rest _
  dsimp only at ok
  split at ok <;> cases ok
  rename_i good
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨empty, _⟩, cover⟩, _⟩, checks⟩ := good
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  have safe := older bound empty (BranchInduct.covers_sound cover).1
  intro k b mem
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  split
  · rename_i yes
    refine ⟨_, c, bound, safe, fun k hk => ?_⟩
    exact ⟨j, hj, (List.mem_singleton.mp hk).symm, holds_sound cover yes⟩
  · rename_i missing
    have no := ((Bool.or_eq_true _ _).mp (List.all_eq_true.mp checks j hj)).resolve_left missing
    obtain ⟨atoms, start⟩ := (Bool.and_eq_true _ _).mp no
    obtain ⟨w, init, conflict⟩ := List.any_eq_true.mp start
    exact ⟨_, w, c, bound, safe, j, hj, rfl, LocalChoices.total_sound cover atoms, init,
      refutes_sound cover (.start init) _ conflict⟩

end F0.V11.Exclusion
