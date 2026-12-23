import StockSteps
import SemCheck

namespace Stock.Family
open SourceSem Ledger InductiveFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- SemCheck consumes the final state first.
def lossTrace (n : Int) :=
  [row ⟨n-1,0⟩, row ⟨n-1,1⟩, row ⟨n,0⟩]

private theorem checkRow (n : Int) (b : Bool) (s : Counts) (hi : n ≤ maxI64)
    (x : 0 ≤ s.free) (y : 0 ≤ s.held) (sum : s.free + s.held ≤ n) :
    diagnose (context n b) (row s) =
      .ok (if s.free + s.held = n then none else some (.predicateFalse 0)) := by
  have d := bridge n b
  have cap : s.held ≤ n := by omega
  have range := in_range (n := s.free + s.held) (by omega) (by omega)
  rw [diagnose,steps n b s hi x y sum,d.slots]
  have slots : (plan n b).slots s =
      [if s.free + s.held = n then .verdict .holds else .verdict .fails, .verdict .holds] := by
    have rn := in_range (n := n) (by omega) hi
    by_cases eq : s.free + s.held = n <;>
      simp [Program.slots,plan,add,checked,range,rn,Bind.bind,Res.bind,pure,cap,eq,predOf]
  rw [slots]
  split <;> rfl

private theorem legal (n : Int) (pos : 1 ≤ n) (hi : n ≤ maxI64) :
    traceB (context n false) [row ⟨n,0⟩] (lossTrace n) = true := by
  have first : Follows (context n false) (row ⟨n,0⟩) (row ⟨n-1,1⟩) := by
    rw [follows hi (by simp; omega) (by simp) (by simp)]
    simp [moves,show n > 0 by omega]
  have second : Follows (context n false) (row ⟨n-1,1⟩) (row ⟨n-1,0⟩) := by
    rw [follows hi (by simp; omega) (by simp) (by simp)]
    apply List.mem_append.mpr
    right
    simp
  simp only [lossTrace,traceB,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨List.mem_singleton.mpr rfl,first⟩,second⟩

#time theorem replay (n : Int) (pos : 1 ≤ n) (hi : n ≤ maxI64) :
    checkViolation (op n false) "conserved" (lossTrace n) (.predicateFalse 0) = true := by
  have start := checkRow n false ⟨n,0⟩ hi (by simp; omega) (by simp) (by simp)
  have mid := checkRow n false ⟨n-1,1⟩ hi (by simp; omega) (by simp) (by simp)
  have last := checkRow n false ⟨n-1,0⟩ hi (by simp; omega) (by simp) (by simp; omega)
  have path := legal n pos hi
  unfold lossTrace at path
  unfold checkViolation
  rw [binding n false (by omega) hi]
  simp [lossTrace,path,start,mid,last,show n-1 ≠ n by omega]

theorem lost_credit (n : Int) (pos : 1 ≤ n) (hi : n ≤ maxI64) :
    ∃ a, InductiveFrame.read (family n false) "conserved" = .ok (some a) ∧
      Violation (operational (family n false) "conserved" (some a))
        "conserved" (lossTrace n) (.predicateFalse 0) :=
  ⟨_,annotation n false,checkViolation_sound (replay n pos hi)⟩

end Stock.Family
