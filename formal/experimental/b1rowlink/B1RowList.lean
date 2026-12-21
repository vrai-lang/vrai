import B1RowProjection

namespace B1.V1.RowAdapter
open Surface F0029 RustSearch Receiver SetupProof Pipeline.Lowering

variable {h : Header} {p : SpockIR.Program} {cs : Columns} {fs : List SpockIR.Field}
  {x : SpockIR.Val} {xs : List SpockIR.Val}

-- Recheck typing on the supplied IR values. The JSON reader's successful
-- vtB test is not available as a proposition to the kernel.
def aligned (h : Header) (p : SpockIR.Program) (xs : List SpockIR.Val) : Bool :=
  layout h p && xs.all (vtB p (stateTy p))

theorem links (ok : aligned h p xs = true) : ∀ x ∈ xs, Violation.RowLink h p x := by
  rw [aligned,Bool.and_eq_true,List.all_eq_true] at ok
  exact fun x mem => rowLink ok.1 (ok.2 x mem)

-- Keep input order for covers as well as for chronological replay.
-- rows is a proof witness only. There is no additional decoded input.
structure Projection (h : Header) (p : SpockIR.Program) (xs : List SpockIR.Val)
    (ss : List SourceSem.Val) : Prop where
  read : sourceRows p xs = some ss
  positions : SameRows p xs (coreRows p xs) ss
  each : ∀ x ∈ xs, Violation.RowLink h p x
  common : ∃ rows : List (State (columns h.state)),
    (∀ r ∈ rows, Receiver.Matches r) ∧ rows.map value = coreRows p xs ∧
    rows.map (Receiver.record h.state.name.text) = ss

theorem project (ok : aligned h p xs = true) : ∃ ss, Projection h p xs ss := by
  have all := links ok
  clear ok
  induction xs with
  | nil => exact ⟨[],rfl,.nil,all,[],by simp,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,same,tgt,src⟩ := all x List.mem_cons_self
    obtain ⟨ss,tail⟩ := ih (fun y m => all y (List.mem_cons_of_mem _ m))
    obtain ⟨rs,valid,core,source⟩ := tail.common
    refine ⟨Receiver.record h.state.name.text r :: ss,?_,.cons src tail.positions,all,
      r :: rs,List.forall_mem_cons.mpr ⟨same,valid⟩,?_,?_⟩
    · rw [sourceRows,src,tail.read]; rfl
    · rw [List.map_cons,tgt,core]; rfl
    · rw [List.map_cons,source]

#print axioms links
#print axioms project
end B1.V1.RowAdapter
