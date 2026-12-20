import FamilyUpdate
import FamilyParts
import FamilyIntTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def extraShape := TypedTLA.Ty.set .atom
def extraType := Check.Ty.set cAtom

def columnTest {Γ} (w : Tm .empty Γ .atom) (v : Tm .empty Γ extraShape) :=
  Tm.mem w v

def columnWrite {Γ} (w : Tm .empty Γ .atom) (v : Tm .empty Γ extraShape) : Tm .empty Γ extraShape :=
  Tm.setUnion v (setLit .atom [w])

def initialColumn : Tm .empty (fun _ => none) extraShape := setLit .atom []
def columnValue := TypedTLA.Val.set []

def generatedTm : Option (Tm .empty (Pipeline.Model.selfTy stateShape) .bool) := none

end F0029.Induction.Run
