import FamilySettings

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

def familyModel (n : Nat) : Pipeline.Model where
  init := (initialAction n).a
  next := (translatedAction n).a
  invs := (generatedTm.toList ++ goalTerms n).map (·.e)
  deadlock := header.deadlock
  cfg := elabCfg

def familyTyped (n : Nat) : TModel :=
  ⟨familyModel n,stateShape,by
    refine ⟨(initialAction n).ok,(translatedAction n).ok,?_,?_,?_,?_,?_,?_,?_⟩
    · intro φ h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact t.ok
    all_goals simp [familyModel]⟩

theorem modelTranslation {n : Nat} {s : Check.St} (c : Components n s) (r : Settings s) :
    trModel s = .ok (familyTyped n) := by
  have inv := r.invs
  unfold Family.requests at inv
  have ranges : typeOkOf s (.def_ stateId) stateShape route.init.2.1 = .ok generatedTm := c.ranges
  simp only [trModel,trModelWith,r.stateful,Bool.false_eq_true,↓reduceIte,c.state,c.behavior,r.assumptions,
    r.constraints,r.steps,r.props,r.terminal,r.deadlock,inv,Option.map_none,Option.getD_none,
    List.mapM_nil,Option.mapM_none,Bind.bind,Except.bind,pure,Except.pure,
    c.start,c.step,ranges,c.goals.terms,fairOf,r.fairness]
  rfl

#print axioms modelTranslation
run_cmd audit ``modelTranslation
end F0029.Induction.Run
