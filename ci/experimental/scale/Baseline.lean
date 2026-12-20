import ScaleInput

namespace F0029.RustSearch.Scale
open Pipeline.Lowering

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def input : SpockIR.Program × List SpockIR.Val := scaleIR%

def baseline (p : SpockIR.Program) (xs : List SpockIR.Val) : Bool :=
  match SpockIR.Ctx.load p with
  | .error _ => false
  | .ok c => (CertifiedRun.cover c xs).toOption.isSome

private theorem checked {p xs} (h : baseline p xs = true) :
    ∃ c, SpockIR.Ctx.load p = .ok c ∧ (∀ x, IRReach c x → x ∈ xs) ∧ IRSafe c := by
  unfold baseline at h
  cases e : SpockIR.Ctx.load p with
  | error => rw [e] at h; cases h
  | ok c =>
    rw [e] at h
    change (CertifiedRun.cover c xs).toOption.isSome = true at h
    refine ⟨c,rfl,CertifiedRun.safe (CertifiedRun.cover_ok ?_)⟩
    cases he : CertifiedRun.cover c xs with
    | error => rw [he] at h; cases h
    | ok => rfl

theorem verified : ∃ c, SpockIR.Ctx.load input.1 = .ok c ∧
    (∀ x, IRReach c x → x ∈ input.2) ∧ IRSafe c :=
  checked (p := input.1) (xs := input.2) (by decide +kernel)

#print axioms verified
end F0029.RustSearch.Scale
