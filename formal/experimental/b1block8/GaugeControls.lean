import GaugeExport

namespace B1.V1.Receiver.Gauge
open Surface F0029 Strict Batch

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

def band := (globals d.h.items)[1]'(by decide +kernel)

-- A helper sees its formal on the right and the new binding in the
-- suffix. Both nested actuals are names declared *after* this helper.
theorem identity :
    ¬ Leaf.Covered band.body ∧
    (q.reading.uses.drop 2).take 4 =
      [⟨.helper,⟨533,538⟩,⟨"early",⟨393,398⟩,.int⟩⟩,
       ⟨.lexical,⟨539,545⟩,⟨"amount",⟨480,486⟩,.int⟩⟩,
       ⟨.lexical,⟨564,570⟩,⟨"amount",⟨524,530⟩,.int⟩⟩,
       ⟨.lexical,⟨576,581⟩,⟨"saved",⟨556,561⟩,.int⟩⟩] ∧
    (site.refs d []).take 4 =
      [⟨.helper,⟨274,281⟩,⟨"in_band",⟨472,479⟩,.flag⟩⟩,
       ⟨.helper,⟨282,287⟩,⟨"later",⟨594,599⟩,.int⟩⟩,
       ⟨.helper,⟨288,292⟩,⟨"copy",⟨672,676⟩,.int⟩⟩,
       ⟨.field,⟨298,304⟩,⟨"amount",⟨19,25⟩,.int⟩⟩] := by
  refine ⟨?_,by rfl',by rfl'⟩
  intro legacy
  cases legacy

def state (i : Int) (b : Bool) : State d.cs := fun j =>
  if j.val = 0 then (.int i,.int i) else (.bool b,.bool b)

theorem valid (i b) : Matches (state i b) :=
  Fin.cases (.int i) (Fin.cases (.flag b) (fun j => Fin.elim0 j))

def run (n : Nat) (i : Int) (b : Bool) :=
  SourceSem.eval n d.ctx (initial d.ctx (state i b)) u.expr

def read (n : Nat) := match Pass.first d.l (globals d.h.items) with
  | .ok (l,[]) => Machine.visit n (actionLayout l []) true [] (some .bool) u.expr
  | _ => none

-- At 7 the written order gives early(later(7)) = 16. Reversing
-- the two would give 12. The second actual is unused but strict.
theorem outcomes :
    run 511 7 false = .ok (.bool true) ∧ run 511 8 false = .ok (.bool false) ∧
    run 511 7 true = .fault ∧
    ∃ t, read 256 = some t ∧ ∀ ys depth δ,
      t.evalIn depth δ (stage (ambient (state 7 false)) ys) = .ok (.bool true) ∧
      t.evalIn depth δ (stage (ambient (state 8 false)) ys) = .ok (.bool false) ∧
      t.evalIn depth δ (stage (ambient (state 7 true)) ys) = .err := by
  have yes : run 511 7 false = .ok (.bool true) := by rfl'
  have no : run 511 8 false = .ok (.bool false) := by rfl'
  have fault : run 511 7 true = .fault := by rfl'
  obtain ⟨_,_,_,done,all⟩ := call
  obtain ⟨_,_,t,_,_,inv,_,go⟩ := all []
  have hit : read 256 = some t := by unfold read; rw [done.firstPass]; exact inv.visit
  refine ⟨yes,no,fault,t,hit,?_⟩
  intro ys depth δ
  have ok (i b z) (h : run 511 i b = .ok (.bool z)) :
      t.evalIn depth δ (stage (ambient (state i b)) ys) = .ok (.bool z) := by
    have seen := go _ (valid i b) ys depth δ
    unfold run at h
    rw [h] at seen
    generalize t.evalIn depth δ _ = v at seen ⊢
    cases seen with | ok same => cases same; rfl
  refine ⟨ok _ _ _ yes,ok _ _ _ no,?_⟩
  have seen := go _ (valid 7 true) ys depth δ
  unfold run at fault
  rw [fault] at seen
  generalize t.evalIn depth δ _ = v at seen ⊢
  cases seen; rfl

theorem gaps :
    run 1 7 true = .gap .fuel ∧ ¬ Related .flag (run 1 7 true) .err ∧ read 1 = none :=
  ⟨by rfl',no_gap,by rfl'⟩

end B1.V1.Receiver.Gauge
