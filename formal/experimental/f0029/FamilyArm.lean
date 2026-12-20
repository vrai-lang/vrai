import FamilyAnnotations
import FamilyChoiceTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Protocols may offer global alternatives before their actor choice. -/
def actorChoice? : _root_.Surface.Block → Option Family.Decl.Arm
  | .mk [] (.mk (.any [] (.arms es)) _) p => es.getLast?.bind fun e => arm? (.mk [] e p)
  | b => arm? b

def actor := (actorChoice? nextHeader.2.body).get (by kernel_rfl)
def stepCx (s : Check.St) := nextCx s (key header.next) nextHeader.2.name.text

theorem actorBound (xs : List Ident) :
    (annotations xs).pat (slot actor.p) = some (.def_ carrierId) := by kernel_rfl

def stateShape := checked.source.plan.state.core

theorem tablesFor (xs : List Ident) (last : Log) :
    TranslationState (resultAt xs last) (declared xs) :=
  complete_tables (declared xs) last stateId header

theorem declared_atoms (xs : List Ident) :
    (declared xs).types[carrierId]? = some ⟨header.carrier.text,.atoms (xs.map Ident.text)⟩ := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

end F0029.Induction.Run
