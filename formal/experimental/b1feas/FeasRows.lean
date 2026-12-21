import RustSearchValidation
import CertifiedRun.Order

/- Only the interface between row evidence and lowering. These are
   conditional observations, with no route, scope, answer or issuer. -/
namespace B1Feas.Rows
open Pipeline Pipeline.Lowering F0029.RustSearch

-- The order check on the decoded program reaches the loaded context,
-- including when constants populate its initially empty value array.
theorem loadedProgram {p : SpockIR.Program} {ir} (h : SpockIR.Ctx.load p = .ok ir) :
    ir.prog = p := by
  unfold SpockIR.Ctx.load at h
  dsimp only at h
  rw [← Array.forIn_toList,bind_pure] at h
  generalize fnEq : (fun (_ : SpockIR.Const) (_ : SpockIR.Ctx) => _) = fn at h
  have loop (xs : List SpockIR.Const) (ctx : SpockIR.Ctx)
      (ok : forIn xs ctx fn = .ok ir) : ir.prog = ctx.prog := by
    induction xs generalizing ctx with
    | nil => cases Except.ok.inj ok; rfl
    | cons k xs ih =>
      rw [List.forIn_cons] at ok
      have step : ∃ c, fn k ctx = .ok (.yield c) ∧ c.prog = ctx.prog := by
        rw [← fnEq] at *
        dsimp only at *
        cases eq : k.value with
        | none => rw [eq] at ok; contradiction
        | some e =>
          rw [eq] at ok
          dsimp only at ok ⊢
          cases ev : SpockIR.eval ctx SpockIR.maxDepth (SpockIR.Env.new k.locals.length) e with
          | error => rw [ev] at ok; contradiction
          | ok v => exact ⟨_,rfl,rfl⟩
      obtain ⟨c,hc,same⟩ := step
      rw [hc] at ok
      exact (ih c ok).trans same
  exact loop _ _ h

structure Profile where
  test : SpockIR.Ctx → Model → Bool
  transfer : ∀ {ir m}, test ir m = true → IRSafe ir → SafeC m

-- Keep order outside the parameter supplied by the provider.
structure Compared (profile : Profile) (ir : SpockIR.Ctx) (m : Model) : Prop where
  order : CertifiedRun.continuationFree ir.prog = true
  same : profile.test ir m = true

variable {profile : Profile} {ir m} {xs : List SpockIR.Val}

theorem closure (h : Compared profile ir m) (cover : CertifiedRun.CoverOK ir xs) :
    (∀ x, IRReach ir x → x ∈ xs) ∧ IRSafe ir ∧ SafeC m := by
  obtain ⟨rows,safe⟩ := CertifiedRun.safe cover
  exact ⟨rows,safe,profile.transfer h.same safe⟩

-- A forward safety implication cannot prove a negative report. Require
-- both checks on the same rows, at their respective indices.
theorem named {i j : Nat} (h : Compared profile ir m)
    (raw : replayB ir i xs = true)
    (target : Witness.replayNamedInvC m ((coreRows ir.prog xs).reverse) j = true) :
    CertifiedRun.continuationFree ir.prog = true ∧ Replay ir i xs ∧ ¬ IRSafe ir ∧
    NamedFailure m ((coreRows ir.prog xs).reverse) j :=
  ⟨h.order,(replay_ok raw).1,(replay_ok raw).2,Witness.replayNamedInvC_sound target⟩

end B1Feas.Rows
