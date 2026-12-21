import FamilyInstance

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem rangeTranslation (xs : List Ident) (last : Log)
    (unit : (resultAt xs last).typeUnits[stateId]? = some 0)
    (_book : entriesAt (resultAt xs last) = annotations xs) :
    typeOkOf (resultAt xs last) (.def_ stateId) stateShape 0 = .ok generatedTm := by
  have no := noRangeAt (tablesFor xs last) unit (fun _ => Tm.var "self")
  simp only [typeOkOf]
  unfold rangeCx at no
  rw [no]
  rfl

#print axioms rangeTranslation
run_cmd audit ``rangeTranslation
end F0029.Induction.Run
