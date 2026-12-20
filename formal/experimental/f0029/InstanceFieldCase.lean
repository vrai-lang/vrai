import InstanceFields
import InstanceConstantCase

namespace F0029.Instance.Case
open _root_.Surface Fields
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def edits := (units[0]!.file.items.mapM (Definitions.edit (ids book))).get (by kernel_rfl)
def populated := Family.Decl.applyEdits (before subject.1 file model units book constants) edits
def ownerId := ((ids book).lookup witness.owner).get (by kernel_rfl)
def stateFields : List Check.Field := match populated.types[ownerId]? with
  | some ⟨_,.struct fs⟩ => fs
  | _ => []

theorem definitions : Defined witness file model units book constants populated ownerId stateFields :=
  Fields.define bindings (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (es := edits)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#eval stateFields.map Check.Field.name
#print axioms definitions
run_cmd Induction.audit ``definitions
end F0029.Instance.Case
