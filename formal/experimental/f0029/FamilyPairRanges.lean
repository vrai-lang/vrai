import FamilyRecordedTr
import FamilyInitialOutcome
import FamilyTranslated
import FamilyRanges

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

theorem atomRangeAt {s : Check.St} {xs : List Ident}
    (t : TranslationState s (declared xs)) : NoRange (rangeCx s) 0 398 cAtom := by
  have vis (i : Nat) : (rangeCx s).st.opaqueTys.contains i = false := by
    change s.opaqueTys.contains i = _
    rw [t.opaqueEq]
    unfold declared
    rw [Methods.frame,(typedAt _).frame]
    rfl
  have types : (rangeCx s).st.types = (declared xs).types := t.types
  exact atom_range (vis carrierId) (by rw [types]; exact declared_atoms xs)

theorem tailRange {s : Check.St} {xs : List Ident}
    (t : TranslationState s (declared xs)) (unit : s.typeUnits[stateId]? = some 0)
    (v : SOpen .empty) :
    tyOk (rangeCx s) 0 400 (.def_ stateId) v =
      tyOk (rangeCx s) 0 399 extraType (fieldS [mapShape,extraShape] 1 v) := by
  have vis (i : Nat) : (rangeCx s).st.opaqueTys.contains i = false := by
    change s.opaqueTys.contains i = _
    rw [t.opaqueEq]
    unfold declared
    rw [Methods.frame,(typedAt _).frame]
    rfl
  have types : (rangeCx s).st.types = (declared xs).types := t.types
  have tag : NoRange (rangeCx s) 0 398 cTag := by
    refine tags_range (vis tagId) (name := (tagsOf tagId).1) (cs := (tagsOf tagId).2)
      (by rw [types]; exact declTags xs) ?_
    let cs := (tagsOf tagId).2
    exact ⟨cs[0]'(of_decide_eq_true (by kernel_rfl)),cs[1]'(of_decide_eq_true (by kernel_rfl)),by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have keyLay : (rangeCx s).lay cAtom = .ok .atom := same_layout t (carrierLayout xs)
  refine record_right (vis stateId) (name := ownerSchema.state) (fs := stateFields)
    (by rw [types]; exact declFields xs) unit (a := cMap) (b := extraType) (by kernel_rfl)
    (same_layout t (mapLayout xs)) (same_layout t (extraLayout xs)) ?_ v
  · exact map_range keyLay (same_layout t (tagLayout xs)) (atomRangeAt t) tag

run_cmd audit ``tailRange

end F0029.Induction.Run
