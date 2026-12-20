import FamilyInstance
import FamilyBoundLookups

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem rangeTranslation (xs : List Ident) (last : Log)
    (unit : (resultAt xs last).typeUnits[stateId]? = some 0)
    (book : entriesAt (resultAt xs last) = annotations xs) :
    typeOkOf (resultAt xs last) (.def_ stateId) stateShape 0 = .ok generatedTm := by
  have r : Recorded (rangeCx (resultAt xs last)) (declared xs) (annotations xs) :=
    ⟨rfl,ordinaryAt _ _,book,tablesFor _ _⟩
  obtain ⟨lo,hi⟩ := translatedBounds r (boundEntries xs last) (Pipeline.Model.selfTy stateShape)
  have tail := tailRange (tablesFor xs last) unit (fun _ => Tm.var "self")
  simp only [typeOkOf]
  unfold rangeCx at tail lo hi
  rw [tail]
  unfold extraType
  rw [tyOk.eq_def]
  simp only [show natNested (.range "0" "1") = false by rfl,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure,lo,hi]
  have field : fieldS (Φ := .empty) [mapShape,extraShape] 1 (fun _ => Tm.var "self")
      (Pipeline.Model.selfTy stateShape) = .ok ⟨.int,Tm.snd (variableAt stampSelf)⟩ := by
    have get : (Tm.var "self" : Tr.E (STm .empty (Pipeline.Model.selfTy stateShape))) =
        .ok ⟨pairShape,variableAt stampSelf⟩ := var_ok _ stampSelf
    have cast := as_type (v := variableAt (Φ := .empty) stampSelf) "a record"
    simp only [fieldS,get,Bind.bind,Except.bind]
    change (match (STm.at ⟨pairShape,variableAt (Φ := .empty) stampSelf⟩ pairShape "a record") with
      | .ok x => Tm.field [mapShape,extraShape] 1 x
      | .error e => .error e) = _
    erw [cast]
    rfl
  rw [field]
  simp only [as_type]
  rfl

#print axioms rangeTranslation
run_cmd audit ``rangeTranslation
end F0029.Induction.Run
