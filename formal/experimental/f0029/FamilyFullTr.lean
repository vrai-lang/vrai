import FamilyFullSettings

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

def familyFull (n : Nat) : TFull where
  model := familyTyped n
  state := route.state
  invNames := (generatedTm.map fun _ => typesName).toList ++ header.invs.map (·.member.text)
  stabs := []
  props := []
  propErrs := []
  ignored := []
  leads := []
  constraintNames := []
  stepConstraintNames := []
  stepPropNames := []
  terminalName := none
  inductiveInv := some generatedTm.toList

theorem fullTranslation {n : Nat} {s : Check.St} (c : Components n s) (r : Settings s) :
    trFull s = .ok (familyFull n) := by
  have inv := r.invs
  unfold Family.requests at inv
  have ranges : typeOkOf s (.def_ stateId) (familyTyped n).S route.init.2.1 = .ok generatedTm := c.ranges
  have rankings : trRankings s (familyTyped n).S = .ok [] := noRankings r
  have props : propsOf s (familyTyped n).S = ([],[]) := noTemporal r
  simp only [trFull,trFullFrom,modelTranslation c r,r.stateful,Bool.false_eq_true,↓reduceIte,
    c.state,c.behavior,r.constraints,r.steps,r.props,r.terminal,inv,Option.map_none,
    Option.getD_none,List.mapM_nil,Option.mapM_none,Bind.bind,Except.bind,
    pure,Except.pure,ranges,c.goals.names,r.fairness,r.temporal,r.inductiveInv,
    props,rankings,noIgnored r]
  rfl

theorem translatedFull (n : Nat) (pos : 0 < n) :
    ∃ s, Components n s ∧ trModel s = .ok (familyTyped n) ∧ trFull s = .ok (familyFull n) := by
  obtain ⟨s,c⟩ := components n pos
  exact ⟨s,c,modelTranslation c (settings c pos),fullTranslation c (settings c pos)⟩

#print axioms translatedFull
run_cmd audit ``translatedFull
end F0029.Induction.Run
