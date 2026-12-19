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

def firstSlot := stateFields[0]'(of_decide_eq_true (by kernel_rfl))
def secondSlot := stateFields[1]'(of_decide_eq_true (by kernel_rfl))
def tagId := typeIndex (valueType firstSlot.ty)
def cAtom := Check.Ty.def_ carrierId
def cTag := Check.Ty.def_ tagId
def cMap := Check.Ty.map cAtom cTag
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

variable {s : Check.St} {xs : List Ident}

abbrev ReadyBody (s : Check.St) (xs : List Ident) :=
  Recorded (bodyCx s) (declared xs) (annotations xs)

theorem noBits {p} (r : ReadyBody s xs)
    (ok : (match (annotations xs).ty (slot p) >>= Front.lay (populatedTypes xs) Front.layDepth with
      | some (.bv ..) => false | _ => true) = true) :
    bvAt (bodyCx s) p = none := by
  apply no_bits r
  have same : (declared xs).types = (populatedTypes xs).types ∧
      (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
    unfold declared
    rewrite [Methods.frame]
    exact ⟨rfl,rfl⟩
  rewrite [funext (layout_eq same.1 same.2 Front.layDepth).1]
  exact ok

theorem declFields (xs : List Ident) :
    (declared xs).types[stateId]? = some ⟨ownerSchema.state,.struct stateFields⟩ := by
  unfold declared
  rewrite [Methods.frame]
  kernel_rfl

theorem visibleState (xs : List Ident) :
    (declared xs).opaqueTys.contains stateId = false := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

theorem fieldsLay (r : ReadyBody s xs) :
    stateFields.mapM (fun fd => (bodyCx s).lay fd.ty) = .ok [mapShape,setShape] := by
  refine two_fields (j := firstSlot.name) (k := secondSlot.name) (u := cMap) (v := cSet)
    r (by kernel_rfl) ?_ ?_ <;> unfold declared <;> rewrite [Methods.frame] <;> kernel_rfl

theorem declTags (xs : List Ident) :
    (declared xs).types[tagId]? = some ⟨(tagsOf tagId).1,.variant (tagsOf tagId).2⟩ := by
  unfold declared
  rewrite [Methods.frame]
  kernel_rfl

end F0029.Induction.Run
