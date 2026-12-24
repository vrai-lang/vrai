import V11Constrain
import V11Replay

/-!
# Certificates for models with constraints

The kernel checks a closed set of states or a trace, as `V11Replay` does for a model without
constraints. A state set does not say how each state was reached, so the check judges every step
again: a target that is in the set may still be one that a step constraint faults on.

No statement depends on this file. `V11Constrain` has what the results mean.
-/

namespace F0.V11
open SourceSem (Failure)
open F0.Canonical (Coverage)
open Surface (Graph)

/-- The constraints let the search go to `w` from here. -/
def admitted (c : Context) (from_ : Option V) (w : V) : Bool :=
  match c.lets from_ w with | .ok true => true | _ => false

/-- The constraints stop the search before `w`, and `w` breaks no invariant. -/
def outside (c : Context) (from_ : Option V) (w : V) : Bool :=
  match c.lets from_ w with | .ok false => c.base.sound w | _ => false

def Lands (c : Context) (all : Tree) (from_ : Option V) (w : V) : Prop :=
  (c.lets from_ w = .ok true ∧ all.has w = true) ∨
    (c.lets from_ w = .ok false ∧ c.base.sound w = true)

/-- Checks `Lands`. Without step constraints a state in the set is admitted from everywhere, and
`goodC` has judged it, so its constraints are not evaluated again. -/
def lands (c : Context) (all : Tree) (from_ : Option V) (w : V) : Bool :=
  if c.steps.isEmpty && all.has w then true else
  match c.lets from_ w with
  | .ok true => all.has w
  | .ok false => c.base.sound w
  | _ => false

/-- An admitted state without a failure, whose steps lead into the set or are rightly stopped. -/
def goodC (c : Context) (all : Tree) (v : V) : Bool :=
  admitted c none v && match c.base.look v with
    | .ok (ws, none) => ws.all (lands c all (some v))
    | _ => false

def startsC (c : Context) (all : Tree) : Bool :=
  !c.constraints.isEmpty && c.base.starts.any all.has && c.base.starts.all (lands c all none)

def CleanC (c : Context) (all t : Tree) : Prop := t.every (goodC c all) = true

theorem CleanC.node {c all l v r} (a : CleanC c all l) (b : goodC c all v = true)
    (d : CleanC c all r) : CleanC c all (.node l v r) := by
  simp only [CleanC, Tree.every] at *
  simp only [a, b, d, Bool.and_self]

theorem admitted_iff {c : Context} {from_ w} :
    admitted c from_ w = true ↔ c.lets from_ w = .ok true := by
  unfold admitted
  split <;> simp_all

theorem outside_sound {c : Context} {from_ w} (h : outside c from_ w = true) :
    c.lets from_ w = .ok false ∧ c.base.sound w = true := by
  unfold outside at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- The premise is what `goodC` says of every state in the set. -/
theorem lands_sound {c : Context} {all from_ w}
    (yes : ∀ v, all.has v = true → c.lets none v = .ok true)
    (h : lands c all from_ w = true) : Lands c all from_ w := by
  unfold lands at h
  split at h
  · rename_i k
    simp only [Bool.and_eq_true, List.isEmpty_iff] at k
    refine .inl ⟨?_, k.2⟩
    rw [Context.lets_stepless k.1, ← Context.lets_none]
    exact yes w k.2
  · split at h
    · exact .inl ⟨by assumption, h⟩
    · exact .inr ⟨by assumption, h⟩
    · cases h

theorem closedC {c : Context} {all} (first : startsC c all = true) (body : CleanC c all all) :
    c.Safe := by
  simp only [startsC, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at first
  obtain ⟨⟨some, v, hv, h⟩, starts⟩ := first
  have at_ : ∀ v, all.has v = true → goodC c all v = true := fun v h =>
    Tree.every_mem body (Tree.mem_of_has h)
  have yes : ∀ v, all.has v = true → c.lets none v = .ok true := fun v h => by
    have := at_ v h
    simp only [goodC, Bool.and_eq_true] at this
    exact admitted_iff.mp this.1
  have edge : ∀ {from_ w}, Lands c all from_ w → c.Boundary from_ w := fun h =>
    h.elim (.inl ·.1) .inr
  have only : ∀ {from_ w}, Lands c all from_ w → c.lets from_ w = .ok true → all.has w = true := by
    intro from_ w h ok
    rcases h with h | h
    · exact h.2
    · rw [h.1] at ok; cases ok
  have step : ∀ v, all.has v = true → c.base.diagnostic v = .ok none ∧
      ∀ w ∈ c.base.edges v, Lands c all (.some v) w := by
    intro v h
    have := at_ v h
    simp only [goodC, Bool.and_eq_true] at this
    obtain ⟨_, k⟩ := this
    split at k
    · rename_i ws e
      simp only [List.all_eq_true] at k
      refine ⟨by simp only [Program.diagnostic, e], fun w hw => ?_⟩
      simp only [Program.edges, e, mem_dedup] at hw
      exact lands_sound yes (k w hw)
    · cases k
  have inside : ∀ v, c.Within v → all.has v = true := by
    intro v h
    induction h with
    | start h ok => exact only (lands_sound yes (starts _ h)) ok
    | step _ e ok ih => exact only ((step _ ih).2 _ e) ok
  rw [Context.filtered (by intro e; simp [e] at some)]
  exact ⟨⟨v, hv, yes v h⟩, fun v h => edge (lands_sound yes (starts v h)),
    fun v h => ⟨(step v (inside v h)).1, fun w hw => edge ((step v (inside v h)).2 w hw)⟩⟩

theorem safeC {g m scope c all} (bound : BoundC g m scope c) (first : startsC c all = true)
    (body : CleanC c all all) : SafeC g m scope := ⟨c, bound, closedC first body⟩

/-- `passes` judges each state of the trace from the one before it, and the first as a start. -/
def brokenC (c : Context) (tr : List V) (f : Failure) : Bool := c.passes tr && broken c.base tr f

theorem violationC {g m scope c tr f} (bound : BoundC g m scope c)
    (h : brokenC c tr f = true) : ViolationC g m scope tr f := by
  simp only [brokenC, Bool.and_eq_true] at h
  exact ⟨c, bound, broken_sound h.2, h.1⟩

end F0.V11
