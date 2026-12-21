import B1Violation
import RustSearchRows

namespace B1.V1.Violation
open Surface F0029 Receiver SetupProof Production Safety

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}
open RustSearch

-- Local obligation for the capture adapter. No trace assumptions or
-- replay results. Both projections apply to the *same* executed IR row.
def RowLink (h : Header) (ir : SpockIR.Program) (x : SpockIR.Val) : Prop :=
  ∃ r : State (columns h.state), Receiver.Matches r ∧
    value r = Pipeline.Lowering.bk ir x ∧
    sourceState ir x = some (record h.state.name.text r)

variable {ir : SpockIR.Program} {xs : List SpockIR.Val} {ss : List SourceSem.Val}

theorem projectRows (link : ∀ x ∈ xs, RowLink h ir x) (read : sourceRows ir xs = some ss) :
    Projects (columns h.state) h.state.name.text (coreRows ir xs).reverse ss := by
  suffices ∃ rows : List (State (columns h.state)), (∀ r ∈ rows, Receiver.Matches r) ∧
      rows.map value = coreRows ir xs ∧ rows.map (record h.state.name.text) = ss by
    obtain ⟨rs,all,tgt,src⟩ := this
    refine ⟨rs.reverse,by simpa using all,?_,?_⟩
    · rw [List.map_reverse,tgt]
    · rw [List.map_reverse,List.reverse_reverse,src]
  induction xs generalizing ss with
  | nil => cases read; exact ⟨[],by simp,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,same,tgt,src⟩ := link x List.mem_cons_self
    cases rest : sourceRows ir xs with
    | none => simp [sourceRows,src,rest] at read
    | some ys =>
      obtain ⟨rs,all,core,source⟩ := ih (fun y m => link y (List.mem_cons_of_mem _ m)) rest
      have eq : record h.state.name.text r :: ys = ss := by simpa [sourceRows,src,rest] using read
      refine ⟨r :: rs,List.forall_mem_cons.mpr ⟨same,all⟩,?_,?_⟩
      · rw [List.map_cons,tgt,core]; rfl
      · rw [List.map_cons,source,eq]

theorem captured {i j a b} (s : Formed g c h q) (room : Within q.cost)
    (accepted : Finite.accepts k (.failure (.invariant i j a b) (coreRows ir xs).reverse) = true)
    (link : ∀ x ∈ xs, RowLink h ir x) (read : sourceRows ir xs = some ss) :
    Exact h q c k i j a b (coreRows ir xs).reverse ss :=
  supplied s room accepted (projectRows link read)

#print axioms projectRows
#print axioms captured
end B1.V1.Violation
