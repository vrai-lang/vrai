import V11Stabilization
import V11LocalProgress
import V11FairTable

/-! A rank on the admitted graph can force a fair behavior to stabilize.
The stationary suffix need not be at a dead end: every state permitting
fair stutter must satisfy every instance. -/
namespace F0.V11.Stabilization
open LocalProgress (idle)

abbrev Rank := Map Nat
def value (r : Rank) (v : V) : Nat := (r.find v).getD 0

def descends (c : ConfinedContext) (r : Rank) (v : V) (raw : List V) : Bool :=
  let ws := raw.filter (admitted c.context (some v))
  (idle c.fairness v || ws.any fun w => !w.same v) &&
    ws.all fun w => w.same v || decide (value r w < value r v)

def holdsAt (q : Rule) (must : Bool) (v : V) (us : List V) : Bool :=
  match q.test us v with
  | .ok (.bool b) => b || !must
  | _ => false

def row (c : ConfinedContext) (q : Rule) (v : V) : Bool :=
  c.fairness.answered v && q.values.all (holdsAt q (idle c.fairness v) v)

def Falling (c : ConfinedContext) (r : Rank) : Prop :=
  ∀ v, c.context.Within v → descends c r v (legal.steps c.base v) = true

theorem lower {c r} (fall : Falling c r) {v w} (hv : c.context.Within v)
    (go : c.context.Moves v w) : w = v ∨ value r w < value r v := by
  rcases go with h | edge
  · exact .inl h
  have all := (Bool.and_eq_true _ _ |>.mp (fall _ hv)).2
  have h := List.all_eq_true.mp all w (mem_onward.mpr edge)
  simpa only [Bool.or_eq_true, same_iff, decide_eq_true_eq] using h

theorem continues {c r} (fall : Falling c r) (v : V) (h : c.context.Within v) : c.Continues v := by
  suffices ∀ n w, c.context.Within w → value r w = n → c.Continues w from this _ v h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw eq
    rcases Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (fall _ hw)).1 with done | step
    · exact LocalProgress.constant done
    · obtain ⟨u, hu, ne⟩ := List.any_eq_true.mp step
      have admitted := mem_onward.mp hu
      have move : c.context.Moves w u := .inr admitted
      have lt := (lower fall hw move).resolve_left fun e => by simp [same_iff.mpr e] at ne
      exact (ih _ (eq ▸ lt) u (.step hw admitted.1 admitted.2) rfl).before move

theorem settles {c r σ} (fall : Falling c r) (run : c.context.Behaves σ) :
    ∃ n, ∀ m, n ≤ m → σ m = σ n := by
  exact constant_of_descent (value r) fun n => lower fall (run.within n) (run.runs n)

theorem checked {g m scope c k q all ns r}
    (bound : BoundQ g m scope c) (reading : read g m c k = some q)
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (first : FastC.starts c.context all ns = true)
    (body : FairTable.Covered ⟨c, descends c r⟩ all all)
    (begins : c.base.starts.any (admitted c.context none) = true)
    (rows : all.every (row c q) = true) : Claim g m scope k := by
  have safe : FastC.Covered c.context all all := body.safe
  have inside := FastC.inside first safe
  have fall : Falling c r := fun v hv => (body v (inside v hv)).2
  have tests := fun v hv => Tree.every_mem rows (inside v hv)
  simp only [row, Bool.and_eq_true, Fairness.answered_iff, List.all_eq_true] at tests
  obtain ⟨v, hv, start⟩ := List.any_eq_true.mp begins
  refine ⟨c, q, bound, reading, ⟨(StepContext.safe_nil free.1).mpr (FastC.closed first safe), by simp [free.2]⟩,
    ⟨v, hv, admitted_iff.mp start⟩, ?_, continues fall, ?_⟩
  · intro w hw
    refine ⟨(tests w hw).1, ?_⟩
    intro us mem
    have ok := (tests w hw).2 us mem
    unfold holdsAt at ok
    split at ok
    · rename_i b e
      exact ⟨b, e⟩
    · cases ok
  · intro σ run fair us mem
    obtain ⟨n, quiet⟩ := settles fall run
    have stop : idle c.fairness (σ n) = true :=
      List.all_eq_true.mpr fun i hi => Fairness.idle_iff.mpr (Recurrence.quiet (fair i hi) quiet)
    have ok := (tests _ (run.within n)).2 us mem
    refine ⟨n, fun m le => ?_⟩
    rw [quiet m le]
    unfold holdsAt at ok
    rw [stop] at ok
    split at ok
    · rename_i b h
      simp at ok
      rw [h, ok]
    · cases ok

end F0.V11.Stabilization
