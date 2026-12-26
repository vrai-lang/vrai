import V11Recurrence
import V11ConfinedCert

/-!
# A local sufficient condition for conditional recurrence

On the common tail of a finite family of FG guards, any change must be
allowed by every guard. At a non-goal state we rule out such a change
and exhibit a raw enabled clause. An infinite constant tail there would
break that clause under either kind of fairness. A separate certificate
checks machine closure, even when the implication holds vacuously.
-/

namespace F0.V11.Recurrence

def disjoint (f : Fairness) (v : V) : Bool :=
  match f.clauses with
  | [] => false
  | k :: ks => match f.changes k v with
    | .ok ws => ws.all fun w => !(ks.all fun j => f.took j v w)
    | _ => false

theorem disjoint_sound {f : Fairness} {v w} (h : disjoint f v = true)
    (all : ∀ k ∈ f.clauses, f.Takes k v w) : False := by
  unfold disjoint at h
  cases e : f.clauses with
  | nil => simp [e] at h
  | cons k ks =>
    rw [e] at all h
    obtain ⟨ws, eq, mem⟩ := all k (by simp)
    simp only [eq, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h
    exact h w mem (fun j hj =>
      Fairness.took_iff.mpr (all j (List.mem_cons_of_mem k hj)))

def row (c : ConfinedContext) (r : Rule) (v : V) : Bool :=
  c.fairness.answered v && r.guards.answered v &&
    match r.goal.truth r.atom v with
    | .ok true => true
    | .ok false => disjoint r.guards v && c.fairness.clauses.any fun k => !c.fairness.idle k v
    | _ => false

theorem row_sound {c : ConfinedContext} {r v} (h : row c r v = true) :
    c.fairness.Answers v ∧ r.guards.Answers v ∧ (∃ b, r.goal.truth r.atom v = .ok b) ∧
    (r.goal.truth r.atom v ≠ .ok true → disjoint r.guards v = true ∧
      ∃ k ∈ c.fairness.clauses, ¬c.fairness.Disabled k v) := by
  simp only [row, Bool.and_eq_true, Fairness.answered_iff] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have ok := h.2
  split at ok
  · rename_i eq
    exact ⟨⟨true, eq⟩, fun no => False.elim (no eq)⟩
  · simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at ok
    obtain ⟨sep, k, mem, en⟩ := ok
    exact ⟨⟨false, by assumption⟩, fun _ => ⟨sep, k, mem, fun d => en (Fairness.idle_iff.mpr d)⟩⟩
  · cases ok

theorem common {P : Clause → Nat → Prop} {ks : List Clause}
    (h : ∀ k ∈ ks, ∃ n, ∀ m, n ≤ m → P k m) :
    ∃ n, ∀ m, n ≤ m → ∀ k ∈ ks, P k m := by
  induction ks with
  | nil => exact ⟨0, by simp⟩
  | cons k ks ih =>
    obtain ⟨n, a⟩ := h k (by simp)
    obtain ⟨l, b⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨max n l, fun m ge i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | mem
    · exact a m (by omega)
    · exact b m (by omega) i mem

theorem no_self {f : Fairness} {k v} (h : f.Takes k v v) : False := by
  obtain ⟨ws, eq, mem⟩ := h
  unfold Fairness.changes at eq
  split at eq <;> try contradiction
  cases eq
  have := (List.mem_filter.mp mem).2
  simp [same_refl] at this

theorem quiet {f : Fairness} {σ k n} (fair : f.Keeps σ k)
    (still : ∀ m, n ≤ m → σ m = σ n) : f.Disabled k (σ n) := by
  rcases fair with h | h
  · split at h
    · obtain ⟨m, ge, d⟩ := h n
      rwa [still m ge] at d
    · obtain ⟨m, d⟩ := h
      have := d (max n m) (by omega)
      rwa [still _ (by omega)] at this
  · obtain ⟨m, ge, t⟩ := h n
    rw [still m ge, still (m + 1) (by omega)] at t
    exact False.elim (no_self t)

theorem recurrent {c : ConfinedContext} {r : Rule} (check : ∀ v, c.context.Within v → row c r v = true)
    {σ} (run : c.context.Behaves σ) (fair : c.fairness.Fair σ) (guards : r.Assumes σ) (n : Nat) :
    ∃ m, n ≤ m ∧ r.goal.truth r.atom (σ m) = .ok true := by
  obtain ⟨l, tail⟩ := common (P := fun k m =>
    σ (m + 1) = σ m ∨ r.guards.Takes k (σ m) (σ (m + 1))) guards
  let i := max l n
  by_cases good : r.goal.truth r.atom (σ i) = .ok true
  · exact ⟨i, Nat.le_max_right _ _, good⟩
  obtain ⟨sep, k, mem, en⟩ := (row_sound (check _ (run.within i))).2.2.2 good
  apply False.elim
  apply en
  apply quiet (fair k mem)
  intro m ge
  induction ge with
  | refl => rfl
  | @step m ge ih =>
    by_cases step : σ (m + 1) = σ m
    · exact step.trans ih
    · rw [← ih] at sep
      exact False.elim (disjoint_sound (w := σ (m + 1)) sep fun j hj =>
        (tail m (Nat.le_trans (Nat.le_max_left _ _) ge) j hj).resolve_left step)

/-- The check of closesQ, split by reachable state for kernel replay. -/
def route (c : ConfinedContext) (ways : Map Way) (v : V) : Bool :=
  (ways.find v).any (leadsQ c ways v)

theorem continuation {c : ConfinedContext} {ways : Map Way}
    (h : ∀ v, c.context.Within v → route c ways v = true)
    (v : V) (hv : c.context.Within v) : c.Continues v := by
  have atState : ∀ n v (x : Way), c.context.Within v → ways.find v = some x →
      x.left = n → c.Continues v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v x within found rank
      have ok := h v within
      simp only [route, found, Option.any_some] at ok
      cases x with
      | loop l =>
        simp only [leadsQ, Bool.and_eq_true] at ok
        obtain ⟨⟨stem, head⟩, fair⟩ := ok
        obtain ⟨runs, fair⟩ := ConfinedContext.fairly_sound fair
        refine ⟨l.run, ?_, runs, fair⟩
        rw [Loop.run, List.isEmpty_iff.mp stem, ← same_iff.mp head]
        simp [Loop.after]
      | step m w =>
        simp only [leadsQ, Bool.and_eq_true] at ok
        obtain ⟨go, next⟩ := ok
        have edge := mem_onward.mp (mem_iff.mp go)
        split at next
        · rename_i y ey
          subst n
          exact (ih y.left (Nat.blt_eq.mp next) w y (within.step edge.1 edge.2) ey rfl).before (.inr edge)
        · cases next
  cases found : ways.find v with
  | none => have := h v hv; simp [route, found] at this
  | some x => exact atState _ v x hv found rfl

theorem checked {g m scope c k r all ways}
    (bound : BoundQ g m scope c) (read : readRule g m c k = some r)
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (first : startsC c.context all = true) (body : CleanC c.context all all)
    (begins : c.base.starts.any (admitted c.context none) = true)
    (rows : all.every (row c r) = true) (closed : all.every (route c ways) = true) :
    Claim g m scope k := by
  have inside := insideC first body
  have check := fun v hv => Tree.every_mem rows (inside v hv)
  obtain ⟨v, hv, ok⟩ := List.any_eq_true.mp begins
  refine ⟨c, r, bound, read, ⟨(StepContext.safe_nil free.1).mpr (closedC first body), by simp [free.2]⟩,
    ⟨v, hv, admitted_iff.mp ok⟩, ?_, continuation (fun w hw => Tree.every_mem closed (inside w hw)),
    fun _ run fair guards => recurrent check run fair guards⟩
  intro w hw
  obtain ⟨a, b, h, _⟩ := row_sound (check w hw)
  exact ⟨a, b, h⟩

end F0.V11.Recurrence
