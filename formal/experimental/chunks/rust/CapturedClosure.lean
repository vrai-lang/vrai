import EffectRows
import IndexedRows

namespace SourceSem.Chunks.Rust

/-- The cover in the source theorem is the very list related to the IR
    stream. The initial context and the generated check are mandatory. -/
structure CapturedClosure (g : Surface.Graph) (m : String) (p : SpockIR.Program)
    (xs : List SpockIR.Val) (ys : List Val) (n : Nat) : Prop where
  rows : Agreement g m p xs ys n
  raw : xs.length = n ∧ xs.Nodup
  safe : Safe g m
  checked : ∃ ctx, load g m = .ready ctx (ys.take 1) ∧ Closure ctx (ys.take 1) ys ∧
    ∀ v ∈ ys, Checks ctx v ∧ generated ctx.frame v = .ok (some (.verdict .holds))

theorem consume {g m p xs ys n} (a : Agreement g m p xs ys n)
    (h : checkSafe g m ys = true) (b : hasBounds g m = true) :
    CapturedClosure g m p xs ys n := by
  refine ⟨a, a.raw, checkSafe_sound h, ?_⟩
  have start := a.initialSource
  unfold sourceStarts at start
  cases ready : load g m <;> simp only [ready, reduceCtorEq, Option.some.injEq] at start
  subst_vars
  exact ⟨_, rfl, allChecks h b ready⟩

#print axioms consume
end SourceSem.Chunks.Rust
