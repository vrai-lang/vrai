import FamilyInitialOutcome
import FamilyPlainRanges

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000
set_option Elab.async false

theorem noRangeAt {s : Check.St} {xs : List Ident}
    (t : TranslationState s (declared xs)) (unit : s.typeUnits[stateId]? = some 0) :
    NoRange (rangeCx s) 0 400 (.def_ stateId) := by
  have vis (i : Nat) : (rangeCx s).st.opaqueTys.contains i = false := by
    change s.opaqueTys.contains i = _
    rw [t.opaqueEq]
    unfold declared
    rw [Methods.frame,(typedAt _).frame]
    rfl
  have types : (rangeCx s).st.types = (declared xs).types := t.types
  have atom (d : Nat) : NoRange (rangeCx s) 0 (d+1) cAtom :=
    atom_range (vis carrierId) (by rw [types]; exact declared_atoms xs)
  have keyLay : (rangeCx s).lay cAtom = .ok .atom := same_layout t (carrierLayout xs)
  have tm : NoRange (rangeCx s) 0 399 (.def_ tmId) := by
    refine plain_variant (vis tmId) (name := (tagsOf tmId).1) (cs := (tagsOf tmId).2)
      (by rw [types]; exact variantAt tmId (by kernel_rfl)) (tmTypes t) ?_
    let first := (tagsOf tmId).2[0]'(of_decide_eq_true (by kernel_rfl))
    rw [show (tagsOf tmId).2 = [first,managerCtor] by kernel_rfl]
    simp only [List.forall_mem_cons,
      show first.fields = [] by kernel_rfl,show managerCtor.fields = [flagField] by kernel_rfl]
    refine ⟨⟨⟨[],rfl⟩,List.forall_mem_nil _⟩,⟨⟨[.bool],?_⟩,?_,List.forall_mem_nil _⟩,List.forall_mem_nil _⟩
    · rw [List.mapM_cons,show flagField.ty = .bool by kernel_rfl]
      rfl
    · rw [show flagField.ty = .bool by kernel_rfl]
      intro v
      rw [tyOk.eq_def]
      rfl
  have msg : NoRange (rangeCx s) 0 398 (.def_ msgId) := by
    refine plain_variant (vis msgId) (name := (tagsOf msgId).1) (cs := (tagsOf msgId).2)
      (by rw [types]; exact variantAt msgId (by kernel_rfl)) (msgTypes t) ?_
    let c := (tagsOf msgId).2[1]'(of_decide_eq_true (by kernel_rfl))
    let a := (tagsOf msgId).2[2]'(of_decide_eq_true (by kernel_rfl))
    rw [show (tagsOf msgId).2 = [messageCtor,c,a] by kernel_rfl]
    simp only [List.forall_mem_cons,
      show c.fields = [] by kernel_rfl,show a.fields = [] by kernel_rfl,
      show messageCtor.fields = [rmField] by kernel_rfl,show rmField.ty = cAtom by kernel_rfl]
    refine ⟨⟨⟨[.atom],?_⟩,atom 396,List.forall_mem_nil _⟩,⟨⟨[],rfl⟩,List.forall_mem_nil _⟩,
      ⟨⟨[],rfl⟩,List.forall_mem_nil _⟩,List.forall_mem_nil _⟩
    rw [List.mapM_cons,show rmField.ty = cAtom by kernel_rfl,keyLay]
    rfl
  refine plain_record (vis stateId) (name := ownerSchema.state) (fs := stateFields)
    (ts := columns) (by rw [types]; exact declFields xs) unit ?_ ?_
  · rw [fieldsAt]
    simp only [List.mapM_cons,List.mapM_nil]
    rw [same_layout t (mapLayout xs),same_layout t (tmLayout xs),same_layout t (voteLayout xs),
      same_layout t (messagesLayout xs)]
    rfl
  · rw [fieldsAt]
    simp only [List.forall_mem_cons]
    exact ⟨managerMapRange t,tm,
      set_range keyLay (atom 397),set_range (same_layout t (msgLayout xs)) msg,List.forall_mem_nil _⟩

#print axioms noRangeAt
run_cmd audit ``noRangeAt
end F0029.Induction.Run
