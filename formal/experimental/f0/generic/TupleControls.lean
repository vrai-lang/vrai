import TupleHandshake
import SemCheck

namespace TupleProof
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

-- A parser refusal or an unproved bridge cannot pass any of these tests.
def Refuted (g : Surface.Graph) (m : String) (bad : Program → Prop) :=
  ∃ p c starts, read g m = some p ∧ load g m = .ready c starts ∧
    Bridge c starts p ∧ bad p ∧ ¬ Obligations p

private theorem refute {g m bad}
    (ready : (F0.loaded g m).isSome) (hit : (read g m).isSome)
    (d : Bridge ((F0.loaded g m).get ready).val.1 ((F0.loaded g m).get ready).val.2
      ((read g m).get hit)) (h : bad ((read g m).get hit))
    (reject : ∀ p, bad p → ¬ Obligations p) : Refuted g m bad :=
  ⟨_,_,_,(Option.some_get hit).symm,((F0.loaded g m).get ready).property,d,h,reject _ h⟩

def fault (p : Program) := p.inv [2] ∧ ¬ p.defined [2]

def escape (xs ys : Row) (p : Program) :=
  p.inv xs ∧ p.defined xs ∧ ys ∈ p.outputs xs ∧ ¬ p.inv ys

private theorem escapes {xs ys} (p : Program) (h : escape xs ys p) (o : Obligations p) : False :=
  h.2.2.2 (o.preserve.use h.1.1 h.1 ys h.2.2.1)

macro "tuple_witness" : tactic =>
  `(tactic| (normalize_program
             simp only [fault, escape, Program.defined, Program.outputs, Actions.rules, Rule.outputs,
               List.flatMap_cons,List.flatMap_nil,List.forall_mem_cons,Rule.choose,Guard.test,
               Operand.value,atI,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
             tuple_simp
             all_goals omega))

theorem overflow :
    Refuted (F0.graph .direct .overflow) "probe" fault ∧
    Violation (F0.graph .direct .overflow) "probe" [F0.row 2,F0.row 0] .stepFault := by
  constructor
  · apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _
      (fun _ h o => h.2 (o.defined.use h.1.1 h.1))
    tuple_witness
  · exact checkViolation_sound (by decide +kernel)

theorem noninductive :
    Refuted (F0.graph .direct .weak) "probe" (escape [1] [3]) ∧
    checkViolation (F0.graph .direct .weak) "probe" [F0.row 3,F0.row 1] (.predicateFalse 1) = false := by
  constructor
  · apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _ escapes
    tuple_witness
  · decide +kernel

def broken : Surface.Graph := fixture% "broken.json"
def state (p : Int) := Layout.row ⟨"State",["p","c","x"]⟩ [p,0,0]

theorem reachable :
    Refuted broken "mc" (escape [0,0,0] [2,0,0]) ∧
    Violation broken "mc" [state 2,state 0] (.predicateFalse 0) ∧
    checkViolation F0.Phase3.handshake "mc" [state 2,state 0] (.predicateFalse 0) = false := by
  refine ⟨?_,checkViolation_sound (by decide +kernel),by decide +kernel⟩
  apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _ escapes
  tuple_witness

end TupleProof
