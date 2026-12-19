import FamilyAnnotations
import FamilyChoiceTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def actor := (arm? nextHeader.2.body).get (by kernel_rfl)
def stepCx (s : Check.St) := nextCx s (key header.next) nextHeader.2.name.text

theorem actorBound (xs : List Ident) :
    (annotations xs).pat (slot actor.p) = some (.def_ carrierId) := by kernel_rfl

def stateShape := checked.source.plan.state.core

theorem tablesFor (xs : List Ident) (last : Log) :
    TranslationState (resultAt xs last) (declared xs) :=
  complete_tables (declared xs) last stateId header

theorem choiceAt (n : Nat) (s t : Check.St)
    (tables : TranslationState s t) (plain : Ordinary s)
    (atoms : t.types[carrierId]? = some ⟨header.carrier.text,.atoms ((labels n).map Ident.text)⟩)
    (book : entriesAt s = annotations (labels n)) :
    let cx := stepCx s
    let Γ := Pipeline.Model.selfTy stateShape
    stepActOf s stateShape route.next Γ true = (do
      return Ta.oneOf (cx.name actor.x.text) (actorSet n) (← armTail stateShape Γ cx actor)) := by
  have bound := (ordinary_reads (cx := stepCx s) plain book actor.p).2.2.1.trans (actorBound _)
  rw [← tables.types] at atoms
  exact arm_step stateShape (Pipeline.Model.selfTy stateShape) actor nextHeader.2
    (key header.next) (by kernel_rfl) (by kernel_rfl) atoms plain.bases bound n (by simp [labels])

theorem declared_atoms (xs : List Ident) :
    (declared xs).types[carrierId]? = some ⟨header.carrier.text,.atoms (xs.map Ident.text)⟩ := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem translateChoice (n : Nat) (last : Log)
    (book : entriesAt (resultAt (labels n) last) = annotations (labels n)) :
    let s := resultAt (labels n) last
    let cx := stepCx s
    let Γ := Pipeline.Model.selfTy stateShape
    stepActOf s stateShape route.next Γ true = (do
      return Ta.oneOf (cx.name actor.x.text) (actorSet n) (← armTail stateShape Γ cx actor)) := by
  exact choiceAt n _ _ (tablesFor _ last) (ordinaryAt _ _) (declared_atoms _) book

#print axioms translateChoice
run_cmd audit ``translateChoice
end F0029.Induction.Run
