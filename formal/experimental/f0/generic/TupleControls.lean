import TupleClock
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
               List.flatMap_cons,List.flatMap_nil,List.forall_mem_cons,Rule.choose,Batch.items,Guard.test,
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
def state (p : Int) := Layout.row ⟨"State",["p","c","x"],[.int,.int,.int]⟩ [p,0,0]

theorem reachable :
    Refuted broken "mc" (escape [0,0,0] [2,0,0]) ∧
    Violation broken "mc" [state 2,state 0] (.predicateFalse 0) ∧
    checkViolation F0.Phase3.handshake "mc" [state 2,state 0] (.predicateFalse 0) = false := by
  refine ⟨?_,checkViolation_sound (by decide +kernel),by decide +kernel⟩
  apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _ escapes
  tuple_witness

def wrap : Surface.Graph := fixture% "wrap.json"
def spike : Surface.Graph := fixture% "spike.json"
def hour (n : Int) := Layout.row ⟨"State",["hr"],[.range 1 12]⟩ [n]
def sample (n : Int) := Layout.row ⟨"Pulse",["level","previous"],[.int,.int]⟩ [n,0]

theorem wrong_wrap :
    Refuted wrap "hc" (escape [12] [0]) ∧
    Violation wrap "hc" [hour 0,hour 12] (.predicateFalse 0) ∧
    checkViolation clock "hc" [hour 0,hour 12] (.predicateFalse 0) = false := by
  refine ⟨?_,checkViolation_sound (by decide +kernel),by decide +kernel⟩
  apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _ escapes
  tuple_witness

-- Any proposal omitting even one start fails the exact source equation.
theorem omitted :
    ∃ c starts, load clock "hc" = .ready c starts ∧ starts.length = 12 ∧
      ∀ p : Program, p.starts.length < 12 → ¬ Bridge c starts p := by
  let loaded := (F0.loaded clock "hc").get (by decide +kernel)
  refine ⟨_,_,loaded.property,rfl,?_⟩
  intro p short d
  have eq := congrArg List.length d.init
  rw [List.length_map] at eq
  change 12 = p.starts.length at eq
  omega

def spikeFault (p : Program) := p.inv [maxI64,0] ∧ ¬ p.defined [maxI64,0]

theorem selected_overflow :
    Refuted spike "pulse" spikeFault ∧
    Violation spike "pulse" [sample maxI64,sample 0] .stepFault ∧
    checkViolation pulse "pulse" [sample maxI64,sample 0] .stepFault = false := by
  refine ⟨?_,checkViolation_sound (by decide +kernel),by decide +kernel⟩
  apply refute (by decide +kernel) (by decide +kernel) (by tuple_bridge) _
    (fun _ h o => h.2 (o.defined.use h.1.1 h.1))
  normalize_program
  unfold spikeFault
  simp only [Program.defined, Actions.rules, List.forall_mem_cons, Rule.choose, Guard.test,
    ite_true, Batch.items]
  tuple_simp

end TupleProof
