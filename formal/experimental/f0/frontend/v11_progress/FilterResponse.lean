import ProgressSym

/-!
# Experimental symbolic responses under state constraints

The original temporal reader leaves constrained queries open. Reuse its property and
fairness compilers, with the admitted behaviors of V11Ranking. A fair step is a raw
change of the action. It must also be an admitted edge to occur in a behavior.
-/

namespace F0.V11.Progress.Filter
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-- Every occurrence, in source order. Keep the constraints on the loaded context. -/
def read (g : Graph) (m : String) : Option (Fairness × List JudgedT) := do
  let (plan, ks) ← (prepare g m).toOption
  guard (!ks.isEmpty)
  let .none ← (leftOut plan "symmetry").toOption | none
  let qs ← (queries plan).toOption
  guard (!qs.isEmpty)
  let fair ← (leftOut plan "fairness").toOption
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let f ← (fairnessOf env defs state fair).toOption
  let js ← qs.mapM fun q => (judgedOfT env defs state q).toOption
  return (f, js)

def Continues (c : Context) (f : Fairness) (v : V) : Prop :=
  ∃ σ : Nat → V, σ 0 = v ∧ (∀ n, σ (n+1) = σ n ∨ c.Goes (σ n) (σ (n+1))) ∧ f.Fair σ

/-- Unsigned. The scope still records every omission of the underlying safety proof.
The additional conclusion is about exactly the source properties and fairness read above. -/
def Claim (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c f js, BoundC g m scope c ∧ c.Safe ∧ read g m = some (f, js) ∧
    (∃ v ∈ c.base.starts, c.lets none v = .ok true) ∧
    (∀ v, c.Within v → Continues c f v ∧
      (∀ l ∈ f.clauses, ∃ ws, f.changes l v = .ok ws) ∧
      (∀ j ∈ js, ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b)) ∧
    ∀ σ, c.Behavior σ → f.Fair σ → ∀ j ∈ js, j.Sat σ

variable {c : Context} {f : Fairness} {l : Clause}

structure Service (c : Context) (f : Fairness) (l : Clause) : Prop where
  only : f.clauses = [l]
  runs : ∀ v, c.Within v → ∃ ws, f.changes l v = .ok ws
  allowed : ∀ v, c.Within v → ∀ w, f.Takes l v w → c.Goes v w ∧ v ≠ w

/-- Serve the single clause whenever it can change the state, and stutter otherwise.
If service ever stops, the action remains disabled. This works for either strength. -/
theorem Service.continues (s : Service c f l) {v} (inv : c.Within v) : Continues c f v := by
  classical
  have step : ∀ a : {x // c.Within x}, ∃ b : {x // c.Within x},
      (f.Disabled l a ∧ b = a) ∨ f.Takes l a b := by
    intro a
    obtain ⟨ws, ran⟩ := s.runs a a.property
    cases ws with
    | nil => exact ⟨a, .inl ⟨ran, rfl⟩⟩
    | cons w ws =>
      have k : f.Takes l a w := ⟨_, ran, List.mem_cons_self⟩
      obtain ⟨⟨edge, yes⟩, _⟩ := s.allowed a a.property w k
      exact ⟨⟨w, .step a.property edge yes⟩, .inr k⟩
  let move := fun a => (step a).choose
  have spec := fun a => (step a).choose_spec
  let run : Nat → {x // c.Within x} := Nat.rec ⟨v, inv⟩ (fun _ a => move a)
  refine ⟨fun n => (run n).val, rfl, fun n => ?_, fun k mem => ?_⟩
  · rcases spec (run n) with ⟨_, h⟩ | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (s.allowed _ (run n).property _ h).1
  · rw [s.only] at mem
    have e := List.mem_singleton.mp mem
    subst k
    by_cases stops : ∃ n, f.Disabled l (run n).val
    · obtain ⟨n, off⟩ := stops
      have eq : move (run n) = run n := by
        rcases spec (run n) with h | ⟨ws, ran, mem⟩
        · exact h.2
        · cases ran.symm.trans off
          cases mem
      have still : ∀ i, n ≤ i → run i = run n := by
        intro i le
        induction le with
        | refl => rfl
        | step le ih => exact (congrArg move ih).trans eq
      left
      split
      · exact fun m => ⟨max n m, Nat.le_max_right .., by dsimp only; rw [still _ (Nat.le_max_left ..)]; exact off⟩
      · exact ⟨n, fun m le => by dsimp only; rw [still m le]; exact off⟩
    · exact .inr fun n => ⟨n, Nat.le_refl _, (spec (run n)).resolve_left fun h => stops ⟨n, h.1⟩⟩

/-- Pending requests cannot stutter forever. Every change must answer the request.
The raw action need not be continuously enabled anywhere else. -/
theorem responds (s : Service c f l) {p q : V → Prop}
    (ready : ∀ v, c.Within v → p v → ¬ q v → ¬ f.Disabled l v)
    (next : ∀ v, c.Within v → p v → ¬ q v → ∀ w, c.Goes v w → v ≠ w → q w)
    {σ} (b : c.Behavior σ) (fair : f.Fair σ) (n : Nat) (trigger : p (σ n)) :
    ∃ m, n ≤ m ∧ q (σ m) := by
  apply Classical.byContradiction
  intro missed
  have no : ∀ m, n ≤ m → ¬ q (σ m) := fun m le yes => missed ⟨m, le, yes⟩
  have pinned : ∀ m, n ≤ m → σ m = σ n := by
    intro m le
    induction le with
    | refl => rfl
    | @step m le ih =>
      rcases b.step m with e | edge
      · exact e.trans ih
      · by_cases e : σ m = σ (m+1)
        · exact e.symm.trans ih
        · exact (no _ (Nat.le.step le) (next _ (b.within m) (ih.symm ▸ trigger) (no _ le) _ edge e)).elim
  have enabled := ready _ (b.within n) trigger (no _ (Nat.le_refl _))
  rcases fair l (by simp [s.only]) with off | ticks
  · split at off
    · obtain ⟨m, le, d⟩ := off n
      exact enabled (pinned _ le ▸ d)
    · obtain ⟨m, d⟩ := off
      exact enabled (pinned _ (Nat.le_max_left n m) ▸ d _ (Nat.le_max_right n m))
  · obtain ⟨m, le, t⟩ := ticks n
    exact (s.allowed _ (b.within m) _ t).2 ((pinned m le).trans (pinned (m+1) (Nat.le.step le)).symm)

end F0.V11.Progress.Filter
