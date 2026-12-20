import FamilyUpdate
import FamilyParts
import FamilyIntTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def extraShape := TypedTLA.Ty.int
def extraType := Check.Ty.range "0" "1"

def columnTest {Γ} (_w : Tm .empty Γ .atom) (v : Tm .empty Γ extraShape) :=
  Tm.eq v (Tm.intLit 1)

def columnWrite {Γ} (_w : Tm .empty Γ .atom) (_v : Tm .empty Γ extraShape) : Tm .empty Γ extraShape :=
  Tm.intLit 1

def initialStamp : Int :=
  (match startField 1 with
   | some (_, .mk (.int i) _) => some i
   | _ => none).get (by kernel_rfl)

def initialColumn : Tm .empty (fun _ => none) extraShape := Tm.intLit initialStamp
def columnValue := TypedTLA.Val.int initialStamp

theorem stampSelf : Pipeline.Model.selfTy stateShape "self" =
    some (.pair (.map .atom (.sum .bool .bool)) .int) := by kernel_rfl

def stampTest : Tm .empty (Pipeline.Model.selfTy stateShape) .bool :=
  Tm.mem (Tm.snd (variableAt stampSelf)) (Tm.rangeSet (Tm.intLit 0) (Tm.intLit 1))

def generatedTm : Option (Tm .empty (Pipeline.Model.selfTy stateShape) .bool) := some stampTest

end F0029.Induction.Run
