import FamilyTranslated
import FamilyRedirect

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 250000
set_option Elab.async false

def dangling := "State::missing"
def wrongTarget (s : Check.St) := reroute s invocation.method dangling

def badNotes (xs : List Ident) :=
  (annotations xs).use invocation.method.span (.fn dangling)

theorem badTail {s xs} (r : Recorded (callerCx s) (declared xs) (badNotes xs)) :
    armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx s) actor =
      .error s!"translator: no function {dangling}" := by
  have miss := ((tablesAt xs).absent dangling (of_decide_eq_true (by kernel_rfl))).2
  have expr : actor.tail = invocation.expr := by kernel_rfl
  unfold armTail
  rewrite [expr]
  exact method_missing r (Γ := actorEnv) (v := "self") (S := stateShape)
    (Alg.act .empty stateShape) (Out.top stateShape) 991 invocation dangling
    (use_here _ _ _) miss (by kernel_rfl) (visibleState _) rfl (by kernel_rfl)

theorem badStep (n : Nat) {s : Check.St}
    (tables : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    stepActOf (wrongTarget s) stateShape route.next (Pipeline.Model.selfTy stateShape) true =
      .error s!"translator: no function {dangling}" := by
  obtain ⟨view,ordinary,notes⟩ := rerouted invocation.method dangling tables plain book
  have bound := (ordinary_reads (cx := stepCx (wrongTarget s)) ordinary notes actor.p).2.2.1
  have same : (badNotes (labels n)).pat (slot actor.p) = some (.def_ carrierId) := by kernel_rfl
  have atoms := declared_atoms (labels n)
  rw [← view.types] at atoms
  have eq := arm_step stateShape (Pipeline.Model.selfTy stateShape) actor nextHeader.2
    (key header.next) (by kernel_rfl) (by kernel_rfl) atoms ordinary.bases
    (bound.trans same) n (by simp [labels])
  have miss := badTail (s := wrongTarget s) (xs := labels n) ⟨rfl,ordinary,notes,view⟩
  refine eq.trans ?_
  change (do
    return Ta.oneOf actorVar (actorSet n)
      (← armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx (wrongTarget s)) actor)) = _
  rw [miss]
  rfl

theorem badCall (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.next (Pipeline.Model.selfTy stateShape) true =
        .ok (translatedAction n) ∧
      stepActOf (wrongTarget (resultAt (labels n) last)) stateShape route.next
        (Pipeline.Model.selfTy stateShape) true = .error s!"translator: no function {dangling}" := by
  obtain ⟨last,run,book⟩ := annotated n pos
  exact ⟨last,run,stepTranslated n _ (tablesFor _ _) (ordinaryAt _ _) book,
    badStep n (tablesFor _ _) (ordinaryAt _ _) book⟩

#print axioms badCall
run_cmd audit ``badCall
end F0029.Induction.Run
