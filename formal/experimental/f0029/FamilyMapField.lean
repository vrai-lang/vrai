import FamilyGoal
import FamilyInitialPair

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def callerCx (s : Check.St) := (stepCx s).bind actor.x.text
theorem carrierLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.def_ carrierId) = some .atom := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem noOps (xs : List Ident) : (declared xs).fxOps = [] := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

def actorVar := nextHeader.2.name.text ++ "." ++ actor.x.text
def actorEnv := (Pipeline.Model.selfTy stateShape).extend actorVar .atom
theorem boundActor : actorEnv actorVar = some .atom := by kernel_rfl

def firstSlot := stateFields[0]'(of_decide_eq_true (by kernel_rfl))
def tagId := typeIndex (valueType firstSlot.ty)
def cAtom := Check.Ty.def_ carrierId
def cTag := Check.Ty.def_ tagId
def cMap := Check.Ty.map cAtom cTag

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

theorem declTags (xs : List Ident) :
    (declared xs).types[tagId]? = some ⟨(tagsOf tagId).1,.variant (tagsOf tagId).2⟩ := by
  unfold declared
  rewrite [Methods.frame]
  kernel_rfl

def startCx (s : Check.St) := initCx s (key header.init) initHeader.2.name.text

def startField (i : Nat) : Option (Ident × SExpr) :=
  match initHeader.2.body with
  | .mk [] (.mk (.struct _ _ given none) _) _ => do
    let (x,some e) ← given[i]? | none
    return (x,e)
  | _ => none

def startMap := (startField 0).get (by kernel_rfl)
def startBinder :=
  (match startMap.2 with
    | .mk (.mapOf _ _ [.mk (.mk (.path ⟨[x],_⟩) _) _ _]) _ => some x
    | _ => none).get (by kernel_rfl)

def startVar := initHeader.2.name.text ++ "." ++ startBinder.text

def rangeCx (s : Check.St) : Cx := {st := s,unit := 0,fn := "type_ok"}

theorem noBits {p cx xs} (r : Recorded cx (declared xs) (annotations xs))
    (ok : (match (annotations xs).ty (slot p) >>= Front.lay (populatedTypes xs) Front.layDepth with
      | some (.bv ..) => false | _ => true) = true) :
    bvAt cx p = none := by
  apply no_bits r
  have same : (declared xs).types = (populatedTypes xs).types ∧
      (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
    unfold declared
    rewrite [Methods.frame]
    exact ⟨rfl,rfl⟩
  rewrite [funext (layout_eq same.1 same.2 Front.layDepth).1]
  exact ok

end F0029.Induction.Run
