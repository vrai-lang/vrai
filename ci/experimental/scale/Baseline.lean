import RustSearchQuote

namespace F0029.RustSearch.Scale
open Pipeline.Lowering

elab "scaleIR%" : term => do
  let text ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse text >>= decode)
  let .closure xs := p.answer | throwError "expected a closure"
  unless CertifiedRun.continuationFree p.program do throwError "ineligible"
  return Lean.toExpr (p.program, xs)

def input : SpockIR.Program × List SpockIR.Val := scaleIR%

def baseline (p : SpockIR.Program) (xs : List SpockIR.Val) : Bool :=
  match SpockIR.Ctx.load p with
  | .error _ => false
  | .ok c => (CertifiedRun.cover c xs).toOption.isSome

set_option maxHeartbeats 0
theorem verified : ∃ c, SpockIR.Ctx.load input.1 = .ok c ∧
    (∀ x, IRReach c x → x ∈ input.2) ∧ IRSafe c := by
  have h : baseline input.1 input.2 = true := by decide +kernel
  unfold baseline at h
  cases e : SpockIR.Ctx.load input.1 with
  | error => rw [e] at h; cases h
  | ok c =>
    rw [e] at h
    refine ⟨c,rfl,CertifiedRun.safe (CertifiedRun.cover_ok ?_)⟩
    cases he : CertifiedRun.cover c input.2 with
    | error => rw [he] at h; cases h
    | ok => rfl

#print axioms verified
end F0029.RustSearch.Scale
