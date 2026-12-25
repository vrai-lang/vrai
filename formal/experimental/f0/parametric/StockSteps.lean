import StockArithmetic

namespace Stock.Family
open SourceSem Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def moves (s : Counts) (b : Bool) : List Val :=
  (if s.free > 0 then [row ⟨s.free - 1,s.held + 1⟩] else []) ++
  (if s.held > 0 then [row ⟨s.free + (if b then 1 else 0),s.held - 1⟩] else [])

private theorem store {c : Ctx} {a : Ledger.Arm} {s : Counts} {v : Int}
    (d : a.stores c) (ok : v > 0 → (a.update s).valid) :
    a.run c s v = .done (if v > 0 then [row (a.update s)] else []) false := by
  rw [Ledger.Arm.run]
  by_cases h : v > 0
  · obtain ⟨x,y⟩ := ok h
    have range {z} (hz : F0.defined z) : checked z = .ok (.int z) := by
      have r : inRange z = true := by simpa [inRange,F0.defined] using hz
      simp [checked,r]
    rw [decide_eq_true h,ite_eq_left h]
    change emit c _ _ _ = _
    rw [range x,range y]
    exact d _
  · rw [decide_eq_false h,ite_eq_right h]
    rfl

-- A weaker sum bound also covers the final, already deficient row. Its step
-- must still be checked because a step fault would outrank predicate failure.
theorem steps (n : Int) (b : Bool) (s : Counts) (hi : n ≤ maxI64)
    (x : 0 ≤ s.free) (y : 0 ≤ s.held) (sum : s.free + s.held ≤ n) :
    step (context n b) (row s) = .done (moves s b) false := by
  have d := bridge n b
  have r : s.free > 0 → ((plan n b).reserve.update s).valid := by
    simp only [plan,Arm.update,Counts.valid,F0.defined,minI64]
    omega
  have k : s.held > 0 → ((plan n b).cancel.update s).valid := by
    cases b <;> simp [plan,Arm.update,Counts.valid,F0.defined,minI64] <;> omega
  rw [d.actions,Program.run,store d.reserve r,store d.cancel k]
  simp [Run.concat,Run.join,moves,plan,Arm.update,Int.sub_eq_add_neg]

theorem mem_dedup {w : Val} {ws : List Val} : w ∈ dedup ws ↔ w ∈ ws := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : w = v
    · simp [dedup,h]
    · simp [dedup,h,ih]

theorem follows {n b} {s : Counts} {w} (hi : n ≤ maxI64)
    (x : 0 ≤ s.free) (y : 0 ≤ s.held) (sum : s.free + s.held ≤ n) :
    Follows (context n b) (row s) w ↔ w ∈ moves s b := by
  simp only [Follows,successors,steps n b s hi x y sum,mem_dedup]

end Stock.Family
