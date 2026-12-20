import InstanceValueCase

/- Change only the numeral at a selected literal site, keeping the key,
unit, span and recorded destination type. -/
namespace F0029.Instance.Case
open _root_.Surface Literal
open Pipeline.Surface.Tr (trDest)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def first := literals.head evaluated.1

theorem original : Literal.Agrees witness inputState first :=
  evaluated.2 _ (List.head_mem evaluated.1)

def result (n : Int) :=
  (trDest 3 .empty (fun _ => none) (context inputState first.key first.pos)
    .int .int (.mk (.int n) first.pos)).map
      (fun t => TypedTLA.evalM machineCfg .empty (fun _ => none) t.e)

theorem result_eq (n : Int) : result n = .ok (Raw.literal n) := by
  unfold result
  rw [Literal.translate (fuel := 0) (cx := context inputState first.key first.pos) original.sites.1 original.sites.2]
  exact congrArg Except.ok (Raw.literal_correct n)

theorem rejectChanged :
    result (first.n + 1) ≠ result first.n ∧
    witness.coreValues.lookup first.key ≠ some (Raw.literal (first.n + 1)) := by
  have different : Raw.literal first.n ≠ Raw.literal (first.n + 1) :=
    of_decide_eq_true (by kernel_rfl)
  rw [result_eq,result_eq,original.core]
  exact ⟨fun eq => different (Except.ok.inj eq.symm), fun eq => different (Option.some.inj eq)⟩

theorem limits :
    result 9223372036854775807 = .ok (.ok (.int 9223372036854775807)) ∧
    result 9223372036854775808 = .ok .err ∧
    result (-9223372036854775808) = .ok (.ok (.int (-9223372036854775808))) ∧
    result (-9223372036854775809) = .ok .err := by
  simp only [result_eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms rejectChanged
#print axioms limits
run_cmd Induction.audit ``rejectChanged
run_cmd Induction.audit ``limits
end F0029.Instance.Case
