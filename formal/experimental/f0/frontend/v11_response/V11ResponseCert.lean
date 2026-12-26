import V11Response
import V11RecurrenceCert
import V11TemporalSplit

/-!
# Response without a product of temporal formulas

A request is pending from a trigger until the first goal, including a
trigger in the middle of a run. A numbered set over-approximates those
states. Every move staying pending must satisfy the local emptiness
certificate, including stutters. By fair_met and Empty.fine_sound no
infinite fair suffix can stay in it.
-/

namespace F0.V11.Response

structure Evidence where
  number : Map Nat
  dead : Empty

def marked (f : Fairness) (i j : Nat) (v w : V) : Arc :=
  ⟨i, j, fairMarks f v w 0 f.clauses⟩

def edge (f : Fairness) (q : Request) (a : Evidence) (v : V) (i : Nat) (w : V) : Bool :=
  said (q.test q.goal w) || (a.number.find w).any fun j =>
    a.dead.fine (fairConds 0 f.clauses) (marked f i j v w)

def valid (c : ConfinedContext) (q : Request) (a : Evidence) (v : V) : Bool :=
  match q.test q.trigger v, q.test q.goal v with
  | .ok p, .ok b => b || match a.number.find v with
    | none => !p
    | some i => (v :: onward c.context v).all (edge c.fairness q a v i)
  | _, _ => false

theorem defined {c q a v} (ok : valid c q a v = true) :
    (∃ b, q.test q.trigger v = .ok b) ∧ ∃ b, q.test q.goal v = .ok b := by
  unfold valid at ok
  split at ok
  · exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
  · cases ok

theorem enters {c q a v} (ok : valid c q a v = true)
    (start : q.test q.trigger v = .ok true) (no : q.test q.goal v ≠ .ok true) :
    ∃ i, a.number.find v = some i := by
  obtain ⟨_, b, goal⟩ := defined ok
  cases b
  · cases eq : a.number.find v with
    | none => simp [valid, start, goal, eq] at ok
    | some i => exact ⟨i, rfl⟩
  · exact False.elim (no goal)

theorem stays {c q a v w i} (ok : valid c q a v = true)
    (miss : q.test q.goal v ≠ .ok true) (here : a.number.find v = some i)
    (move : c.context.Moves v w) (no : q.test q.goal w ≠ .ok true) :
    ∃ j, a.number.find w = some j ∧
      a.dead.fine (fairConds 0 c.fairness.clauses) (marked c.fairness i j v w) = true := by
  obtain ⟨⟨_, p⟩, b, goal⟩ := defined ok
  have mem : w ∈ v :: onward c.context v :=
    List.mem_cons.mpr (move.imp_right mem_onward.mpr)
  cases b
  · simp only [valid, p, goal, here, Bool.false_or] at ok
    have h := List.all_eq_true.mp ok w mem
    simp only [edge, Bool.or_eq_true, said_iff, no, false_or] at h
    cases eq : a.number.find w with
    | none => simp [eq] at h
    | some j => exact ⟨j, rfl, by simpa only [eq, Option.any_some] using h⟩
  · exact False.elim (miss goal)

theorem answered {c : ConfinedContext} {q a σ}
    (checked : ∀ v, c.context.Within v → valid c q a v = true)
    (run : c.context.Behaves σ) (fair : c.fairness.Fair σ) : q.Owed σ := by
  intro n start
  apply Classical.byContradiction
  intro never
  let τ := fun m => σ (n + m)
  have miss : ∀ m, q.test q.goal (τ m) ≠ .ok true :=
    fun m ok => never ⟨n + m, Nat.le_add_right _ _, ok⟩
  have good : ∀ m, valid c q a (τ m) = true := fun m => checked _ (run.within (n + m))
  have moves : ∀ m, c.context.Moves (τ m) (τ (m + 1)) := fun m => run.runs (n + m)
  have numbered : ∀ m, ∃ i, a.number.find (τ m) = some i := by
    intro m
    induction m with
    | zero => exact enters (good 0) start (miss 0)
    | succ m ih =>
      obtain ⟨i, eq⟩ := ih
      obtain ⟨j, next, _⟩ := stays (good m) (miss m) eq (moves m) (miss (m + 1))
      exact ⟨j, next⟩
  let num := fun m => (a.number.find (τ m)).getD 0
  have eq : ∀ m, a.number.find (τ m) = some (num m) := by
    intro m
    obtain ⟨i, h⟩ := numbered m
    simp [num, h]
  let e := fun m => marked c.fairness (num m) (num (m + 1)) (τ m) (τ (m + 1))
  have suffix : c.fairness.Fair τ := (Fairness.fair_shift (n := n) fun _ => rfl).mp fair
  have met : ∀ k ∈ fairConds 0 c.fairness.clauses, k.Met e :=
    fair_met suffix fun _ _ h => h
  apply Empty.fine_sound (e := e) (fun _ => rfl) met (p := a.dead) 0
  intro m _
  obtain ⟨j, next, fine⟩ := stays (good m) (miss m) (eq m) (moves m) (miss (m + 1))
  cases Option.some.inj (next.symm.trans (eq (m + 1)))
  exact fine

abbrev Proofs := List (Request × Evidence)

def row (c : ConfinedContext) (xs : Proofs) (v : V) : Bool :=
  c.fairness.answered v && xs.all fun x => valid c x.1 x.2 v

theorem checked {g m scope c k all ways} {xs : Proofs}
    (bound : BoundQ g m scope c) (readings : read g m c k = some (xs.map Prod.fst))
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (first : startsC c.context all = true) (body : CleanC c.context all all)
    (begins : c.base.starts.any (admitted c.context none) = true)
    (rows : all.every (row c xs) = true) (closed : all.every (Recurrence.route c ways) = true) :
    Claim g m scope k := by
  have inside := insideC first body
  have check := fun v hv => Bool.and_eq_true _ _ |>.mp (Tree.every_mem rows (inside v hv))
  obtain ⟨v, hv, ok⟩ := List.any_eq_true.mp begins
  refine ⟨c, _, bound, readings, ⟨(StepContext.safe_nil free.1).mpr (closedC first body), by simp [free.2]⟩,
    ⟨v, hv, admitted_iff.mp ok⟩, ?_, Recurrence.continuation (fun w hw => Tree.every_mem closed (inside w hw)), ?_⟩
  · intro w hw
    refine ⟨Fairness.answered_iff.mp (check w hw).1, ?_⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact defined (List.all_eq_true.mp (check w hw).2 x hx)
  · intro σ run fair q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact answered (a := x.2) (fun w hw => List.all_eq_true.mp (check w hw).2 x hx) run fair

end F0.V11.Response
