import FamilyRecordedTr
import FamilyRanges

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

def rangeCx (s : Check.St) : Cx := {st := s,unit := 0,fn := "type_ok"}

theorem tagLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth cTag = some tagTy := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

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
    refine tags_range (vis tagId) (name := (tagsOf tagId).1) (cs := (tagsOf tagId).2)
      (by rw [types]; exact declTags xs) ?_
    let cs := (tagsOf tagId).2
    exact ⟨cs[0]'(of_decide_eq_true (by kernel_rfl)),cs[1]'(of_decide_eq_true (by kernel_rfl)),by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have keyLay : (rangeCx s).lay cAtom = .ok .atom := same_layout t (carrierLayout xs)
  refine record_range (vis stateId) (name := ownerSchema.state) (fs := stateFields)
    (by rw [types]; exact declFields xs) unit (a := cMap) (b := cSet) (by kernel_rfl)
    (same_layout t (mapLayout xs)) (same_layout t (setLayout xs)) ?_ ?_
  · exact map_range keyLay (same_layout t (tagLayout xs)) atom tag
  · exact set_range keyLay atom

theorem unitsUnchanged (t : Check.St) (last : Log) (id : Nat) (h : Frame.Header) :
    (completed t last id h).typeUnits = t.typeUnits := by
  have keep (rs : List Frame.Ref) (a : Check.St) :
      (rs.foldl recordRef a).typeUnits = a.typeUnits := by
    induction rs generalizing a with
    | nil => rfl
    | cons p ps ih => exact ih (recordRef a p)
  exact keep h.invs (after id (putLog t last) h.init h.next)

theorem noTypeCheck (xs : List Ident) (last : Log) :
    typeOkOf (resultAt xs last) (.def_ stateId) stateShape 0 = .ok none := by
  have unit : (resultAt xs last).typeUnits[stateId]? = some 0 := by
    unfold resultAt
    rw [show (clearEffects _).typeUnits = (declared xs).typeUnits from
      unitsUnchanged (declared xs) last stateId header]
    unfold declared
    rw [Methods.frame]
    kernel_rfl
  have no := noRangeAt (tablesFor xs last) unit (fun _ => Tm.var "self")
  simp only [typeOkOf]
  unfold rangeCx at no
  rw [no]
  rfl

#print axioms noTypeCheck
run_cmd audit ``noTypeCheck
end F0029.Induction.Run
