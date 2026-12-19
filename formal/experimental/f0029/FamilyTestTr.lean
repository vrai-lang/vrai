import FamilyUpdate
import FamilyParts

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def tagTy := TypedTLA.Ty.sum .bool .bool
def mapShape := TypedTLA.Ty.map .atom tagTy
def setShape := TypedTLA.Ty.set .atom
def pairShape := TypedTLA.Ty.pair mapShape setShape

def secondSlot := stateFields[1]'(of_decide_eq_true (by kernel_rfl))
def cSet := Check.Ty.set cAtom

theorem viewSelf : updateEnv "self" = some pairShape := by kernel_rfl
theorem viewParam : updateEnv paramVar = some .atom := by kernel_rfl

def recordTm := variableAt (Φ := .empty) viewSelf
def workerTm := variableAt (Φ := .empty) viewParam
def leftTag : Tm .empty updateEnv tagTy := Tm.inl .bool (Tm.boolLit false)
def rightTag : Tm .empty updateEnv tagTy := Tm.inr .bool (Tm.boolLit false)

def testTm :=
  Tm.or (Tm.eq (Tm.mapIdx (Tm.fst recordTm) workerTm) leftTag)
    (Tm.mem workerTm (Tm.snd recordTm))

theorem mapLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth cMap = some mapShape := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem tagLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth cTag = some tagTy := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

variable {s : Check.St} {xs : List Ident}

abbrev ReadyBody (s : Check.St) (xs : List Ident) :=
  Recorded (bodyCx s) (declared xs) (annotations xs)

theorem fieldsLay (r : ReadyBody s xs) :
    stateFields.mapM (fun fd => (bodyCx s).lay fd.ty) = .ok [mapShape,setShape] := by
  refine two_fields (j := firstSlot.name) (k := secondSlot.name) (u := cMap) (v := cSet)
    r (by kernel_rfl) ?_ ?_ <;> unfold declared <;> rewrite [Methods.frame] <;> kernel_rfl

end F0029.Induction.Run
