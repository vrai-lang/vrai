import TransitionRows
import CapturedClosure
import SpockIR.Constraint

namespace SourceSem.Chunks.Rust

/-- A clean observation includes all emitted candidates before dropping
    duplicates. Every candidate belongs to the original cover, and every
    target in it is enabled exactly when its source partner follows. -/
structure AgreedStep (ir : SpockIR.Ctx) (ctx : Ctx) (l : Layout)
    (xs : List SpockIR.Val) (x : SpockIR.Val) (y : Val)
    (raw distinct : Nat) (us : List SpockIR.Val) (vs : List Val) : Prop where
  irRun : ir.successors x = .ok us
  sourceRun : step ctx y = .done vs false
  ordered : SameRows l us vs
  closed : us ⊆ xs
  occurrences : us.length = raw
  first : SameRows l (firstIR us) (successors ctx y)
  destinations : (firstIR us).length = distinct
  enabled : ∀ u ∈ xs, ∀ v, project l u = some v →
    (u ∈ us ∧ ir.inModel x u = .ok true ↔ Follows ctx y v)

/-- Equality of observations over the whole captured inventory. Loading,
    initial emissions, both filters and the earlier generated-check closure
    are part of the same statement. No claim about an unobserved VM trace. -/
structure TransitionAgreement (g : Surface.Graph) (m : String) (p : SpockIR.Program)
    (xs : List SpockIR.Val) (ys : List Val) (n raw distinct : Nat) : Prop where
  captured : CapturedClosure g m p xs ys n
  complete : ∃ l ir ctx, layout g m p = some l ∧ SameRows l xs ys ∧
    SpockIR.Ctx.load p = .ok ir ∧ load g m = .ready ctx (ys.take 1) ∧
    ir.initStates = .ok (xs.take 1) ∧
    runBody ctx none ctx.frame.init = .done (ys.take 1) false ∧
    SameRows l (xs.take 1) (ys.take 1) ∧
    (∀ x, ir.stateIn x = .ok true) ∧ (∀ x u, ir.inModel x u = .ok true) ∧
    ∀ x ∈ xs, ∀ y, project l x = some y →
      ∃ us vs, AgreedStep ir ctx l xs x y raw distinct us vs

/-- Exclude assumptions, reductions and filters. Recheck the source's
    initial candidate list before the deduplication in SourceSem.load. -/
def plainStart (g : Surface.Graph) (m : String) (p : SpockIR.Program) (ys : List Val) : Bool :=
  match SpockIR.Ctx.load p, load g m with
  | .ok ir, .ready ctx _ =>
    let model := ir.prog.model
    model.assumptions.isEmpty && model.symmetry.isEmpty && model.view.isNone &&
      model.constraints.isEmpty && model.stepConstraints.isEmpty &&
      decide (runBody ctx none ctx.frame.init = .done (ys.take 1) false)
  | _, _ => false

variable {key : Val → Nat} {g : Surface.Graph} {m : String} {p : SpockIR.Program}
  {xs : List SpockIR.Val} {ys : List Val} {n raw distinct : Nat}

theorem cleanStep_sound {ir : SpockIR.Ctx} {ctx : Ctx} {l : Layout} {x y}
    (rows : SameRows l xs ys) (nd : ys.Nodup)
    (keep : ∀ u, ir.inModel x u = .ok true)
    (ok : cleanStep key xs ys raw distinct (ir.successors x) (step ctx y) = true) :
    ∃ us vs, AgreedStep ir ctx l xs x y raw distinct us vs := by
  unfold cleanStep at ok
  split at ok
  · rename_i us vs hi hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨pairs, sub⟩ := matchOutputs_sound rows ok.1.1
    have first := rows.first nd pairs sub
    have succ : successors ctx y = dedup vs := by rw [successors, hs]
    refine ⟨us, vs, hi, hs, pairs, sub, pairs.length.trans ok.1.2,
      by rw [succ]; exact first, first.length.trans ok.2, ?_⟩
    intro u hu v eq
    rw [Follows, succ, keep, eq_self, and_true, ← @firstIR_mem us u]
    exact rows.edge nd hu eq first (fun _ hw => sub (firstIR_mem.mp hw))
  · contradiction

theorem agreeTransitions (c : CapturedClosure g m p xs ys n)
    (start : plainStart g m p ys = true)
    (checks : remainingSteps (compareAt key g m p xs ys raw distinct) (xs.zip ys) 0 = true) :
    TransitionAgreement g m p xs ys n raw distinct := by
  obtain ⟨l, decls, rows⟩ := c.rows.paired
  obtain ⟨ctx, ready, _⟩ := c.checked
  have init := c.rows.initialIR
  unfold irStarts at init
  cases loaded : SpockIR.Ctx.load p with
  | error e => simp [loaded, Except.toOption] at init
  | ok ir =>
    have issued : ir.initStates = .ok (xs.take 1) := by
      rw [loaded] at init
      change ir.initStates.toOption = some _ at init
      cases hi : ir.initStates <;> simp [hi, Except.toOption] at init
      rw [init]
    simp only [plainStart, loaded, ready, Bool.and_eq_true, List.isEmpty_iff,
      decide_eq_true_eq] at start
    have state := SpockIR.Ctx.stateOk_nil (c := ir) start.1.1.2
    have keep : ∀ x u, ir.inModel x u = .ok true :=
      fun x u => (ir.inModel_ok_true x u).mpr
        ⟨state u, SpockIR.Ctx.stepOk_nil start.1.2 x u⟩
    have starts : SameRows l (xs.take 1) (ys.take 1) := by
      cases rows with
      | nil => exact .nil
      | cons eq => exact .cons eq .nil
    refine ⟨c, l, ir, ctx, decls, rows, loaded, ready, issued, start.2,
      starts, fun x => SpockIR.holds_iff.mp (state x), keep, ?_⟩
    simp only [remainingSteps, List.drop_zero, List.all_eq_true] at checks
    intro x mem y eq
    have pass := checks (x,y) (rows.pair mem eq)
    rw [compareAt, loaded, ready] at pass
    exact cleanStep_sound rows c.rows.distinct (keep x) pass

#print axioms agreeTransitions
run_cmd audit ``cleanStep_sound
run_cmd audit ``agreeTransitions
end SourceSem.Chunks.Rust
