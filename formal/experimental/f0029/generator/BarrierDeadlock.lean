import FiniteVerify
import BarrierRows

/- Separate deadlock from fault and predicate failure at the actual
   two-peer anchor, including the opposite order of boot actions. -/
namespace F0029.Finite.Run.Blocked
open F0029.Barrier Machine Pipeline TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

def states := [start,first,second,F0029.Barrier.ready]
def path := [F0029.Barrier.ready,first,start]

theorem reached :
    claim = .failure .deadlock path ∧ checked.source.trace path ∧
    checked.source.successors F0029.Barrier.ready = ([],false) ∧
    checked.source.frame.header.deadlock = true ∧ ¬ checked.source.safe := by
  have found : claim = .failure .deadlock path := rfl
  have valid := verified.2.result
  rw [found] at valid
  obtain ⟨_,trace,_,_,_,_,unsafeSource⟩ := valid
  exact ⟨found,trace,by decide +kernel,by decide +kernel,unsafeSource⟩

def good (v : Val) : Bool :=
  decide (checked.source.observations v = [.ok (.bool true),.ok (.bool true)]) &&
  !(checked.source.successors v).2 &&
  (checked.source.successors v).1.all (fun w => decide (w ∈ states))

theorem predicatesHold (v : Val) (reach : Reachable checked.source.starts checked.source.follows v) :
    checked.source.observations v = [.ok (.bool true),.ok (.bool true)] ∧
    (checked.source.successors v).2 = false := by
  have closed : states.all good = true := by decide +kernel
  simp only [List.all_eq_true,good,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at closed
  have member : v ∈ states := by
    induction reach with
    | init h =>
      have init : checked.source.initial = ([start],false) := by decide +kernel
      simp only [Source.starts,init,List.mem_singleton] at h
      exact h.symm ▸ List.Mem.head _
    | step _ move ih =>
      rcases move with edge | rfl
      · exact (closed _ ih).2 _ edge
      · exact ih
  exact (closed _ member).1

#print axioms reached
#print axioms predicatesHold
run_cmd Induction.audit ``reached
run_cmd Induction.audit ``predicatesHold
end F0029.Finite.Run.Blocked
