import FamilyManagerMap

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem mapState : mapShape = stateShape := by kernel_rfl

def initialAction (n : Nat) := Ta.ret ((mapTm n).cast mapState)

variable {s : Check.St} {n : Nat}

theorem startLayout {xs : List Ident} {cx : Cx}
    (r : Recorded cx (declared xs) (annotations xs)) :
    stateFields.mapM (fun fd => cx.lay fd.ty) = .ok [mapShape] := by
  rw [show stateFields = [firstSlot] by kernel_rfl,List.mapM_cons,List.mapM_nil]
  rw [show firstSlot.ty = cMap by kernel_rfl,same_layout r.tables (mapLayout xs)]
  rfl

theorem initialTranslation
    (r : Recorded (startCx s) (declared (labels n)) (annotations (labels n))) :
    stepActOf s stateShape route.init (fun _ => none) false = .ok (initialAction n) := by
  unfold initialAction
  refine init_return initHeader.2 mapState rfl ?_
  refine initial_single (f := firstSlot) (i := startMap.1) (l := startMap.2) r (by kernel_rfl)
    ((layoutAt _).trans (congrArg some mapState.symm)) (declFields _) (startLayout r)
    (by kernel_rfl) (by kernel_rfl) ?_
  exact destination r (by kernel_rfl) (by kernel_rfl) rfl (initialMapTr r)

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
  have atom : NoRange (rangeCx s) 0 398 cAtom :=
    atom_range (vis carrierId) (by rw [types]; exact declared_atoms xs)
  have tag : NoRange (rangeCx s) 0 398 cTag := by
    refine four_range (vis tagId) (name := (tagsOf tagId).1) (cs := (tagsOf tagId).2)
      (by rw [types]; exact declTags xs) ?_
    let cs := (tagsOf tagId).2
    exact ⟨cs[0]'(of_decide_eq_true (by kernel_rfl)),cs[1]'(of_decide_eq_true (by kernel_rfl)),
      cs[2]'(of_decide_eq_true (by kernel_rfl)),cs[3]'(of_decide_eq_true (by kernel_rfl)),
      by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have keyLay : (rangeCx s).lay cAtom = .ok .atom := same_layout t (carrierLayout xs)
  refine single_range (vis stateId) (name := ownerSchema.state) (fs := stateFields)
    (by rw [types]; exact declFields xs) unit (a := cMap) (by kernel_rfl)
    (same_layout t (mapLayout xs)) ?_
  exact map_range keyLay (same_layout t (tagLayout xs)) atom tag

#print axioms initialTranslation
run_cmd audit ``initialTranslation
#print axioms noRangeAt
run_cmd audit ``noRangeAt
end F0029.Induction.Run
