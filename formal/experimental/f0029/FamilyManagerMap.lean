import FamilyMapField
import FamilySingle

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def generatedTm : Option (Tm .empty (Pipeline.Model.selfTy stateShape) .bool) := none

def tagTy := TypedTLA.Ty.sum .bool (.sum .bool (.sum .bool .bool))
def mapShape := TypedTLA.Ty.map .atom tagTy

def working {Γ} : Tm .empty Γ tagTy := Tm.inl _ (Tm.boolLit false)
def prepared {Γ} : Tm .empty Γ tagTy := Tm.inr _ (Tm.inl _ (Tm.boolLit false))
def committed {Γ} : Tm .empty Γ tagTy := Tm.inr _ (Tm.inr _ (Tm.inl _ (Tm.boolLit false)))
def aborted {Γ} : Tm .empty Γ tagTy := Tm.inr _ (Tm.inr _ (Tm.inr _ (Tm.boolLit false)))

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

def mapTm (n : Nat) : Tm .empty (fun _ => none) mapShape :=
  Tm.mapOf startVar (actorSet n) working

variable {s : Check.St} {n : Nat}

theorem initialMapTr (r : Recorded (startCx s) (declared (labels n)) (annotations (labels n))) :
    Family.Decl.Term (startCx s) 994 startMap.2 (mapTm n) := by
  have bound : Recorded ((startCx s).bind startBinder.text)
      (declared (labels n)) (annotations (labels n)) := ⟨r.unit,r.plain,r.book,r.tables⟩
  unfold mapTm
  refine map_term r (by kernel_rfl) (mapLayout _) (declared_atoms _) (by simp [labels])
    (by kernel_rfl) (by kernel_rfl) ?_
  refine Term.expect rfl ?_
  exact four_tag (i := 0) bound (by kernel_rfl) (declTags _) (by kernel_rfl) rfl

#print axioms initialMapTr
run_cmd audit ``initialMapTr
end F0029.Induction.Run
