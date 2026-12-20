import FamilyTemplate
import FamilySafetyTransfer
import Pipeline.Surface.Tr.Reading

/- The proposed output is data. A kernel comparison checks its behavior
   against a structural derivation. Translation success is a separate goal. -/
namespace F0029.Bridge.Pattern
open Machine Family.Template Pipeline TypedTLA
set_option Elab.async false

def variableName : Var := "#domain"
def carrier (n : Nat) := atoms (List.range n)

def generalizeModel (m : Model) : Model :=
  {m with init := abstrA variableName (carrier 2) m.init
          next := abstrA variableName (carrier 2) m.next
          invs := m.invs.map (abstr variableName (carrier 2))}

def specialize (m : Model) (n : Nat) : Model :=
  {m with init := substA variableName (carrier n) m.init
          next := substA variableName (carrier n) m.next
          invs := m.invs.map (subst variableName (carrier n))}

structure Compared (s t : Model) : Prop where
  start : checkAction machineCfg [variableName] s.init t.init = true
  step : checkAction machineCfg ["self",variableName] s.next t.next = true
  predicates : checkPreds machineCfg ["self",variableName] s.invs t.invs = true
  config : t.cfg = machineCfg
  plain : t.plain = true
  empty : t.assumes = []

theorem compared {s t : Model} {g name} {c : Checked g name} {n : Nat}
    (checked : Compared s t)
    (start : c.model.init = (specialize s n).init)
    (step : c.model.next = (specialize s n).next)
    (preds : c.model.invs = (specialize s n).invs)
    (empty : c.source.assumptions = [])
    (policy : t.deadlock = c.source.frame.header.deadlock) :
    Family.OutcomesAgree (specialize t n) c.source := by
  refine ⟨checked.plain,?_,?_,?_,?_,policy⟩
  · simp [specialize,checked.empty,empty]
  · rw [← c.initial, start]
    unfold Model.evA
    rw [show (specialize t n).cfg = machineCfg from checked.config]
    exact outcomes (fun _ _ => atoms_eval _) checked.start (defined_closed _ _)
  · intro v
    rw [← c.successors, step]
    unfold Model.evA
    rw [show (specialize t n).cfg = machineCfg from checked.config]
    exact outcomes (fun _ _ => atoms_eval _) checked.step (defined_self v _ _)
  · intro v
    rw [← c.observations, preds]
    unfold Model.ev
    rw [show (specialize t n).cfg = machineCfg from checked.config]
    exact readings (fun _ _ => atoms_eval _) checked.predicates (defined_self v _ _)

#print axioms compared
run_cmd Induction.audit ``compared
end F0029.Bridge.Pattern
