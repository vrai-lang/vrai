import BehaviorStatementV11

/-!
# Standalone fairness from every reachable state

The safety claim is unchanged. In the absence of temporal queries and fair
requests, account for the declaration by checking the actions and a common
fair future from every reachable state. Keep empty expansions open.
-/
namespace ContinuationStatementV11
open Surface F0.V11
open SourceDraft (Setting Scope)

/-- Read the clauses without running init. Symbolic certificates bind the
same state context through the induction proof. -/
def declaration (g : Graph) (m : String) : Option (List Instance × Fairness) := do
  let .ok (plan, []) := prepare g m | none
  let .ok [] := queries plan | none
  let .ok none := leftOut plan "symmetry" | none
  let .ok (some setting) := leftOut plan "fairness" | none
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let .ok x := readingOf env defs state (some setting) | none
  guard (!x.expansion.instances.isEmpty && x.expansion.vacant.isEmpty)
  return (x.expansion.instances, x.expansion.fairness)

def read (g : Graph) (m : String) : Option (List Instance × TemporalContext) := do
  let (instances, f) ← declaration g m
  let .ok c := readR g m .finite | none
  guard (c.standings.all fun x => x.2 ≠ .fair)
  return (instances, ⟨c, f, [], []⟩)

def remaining (instances : List Instance) (omitted : List Setting) : Option (List Setting) := do
  let first ← instances.head?
  let key := ("fairness", first.at_.position)
  guard (omitted.count key == 1)
  return omitted.erase key

def Checked (c : TemporalContext) : Prop :=
  ∀ v, Reached c.base v → c.fairness.Answers v ∧ c.Continues v

structure Claim (g : Graph) (m : String) (instances : List Instance) (scope inner : Scope)
    (statement : Prop) : Prop where
  holds : statement
  accounted : remaining instances inner.omitted = some scope.omitted
  closed : ∃ c, read g m = some (instances, c) ∧ Checked c

theorem claim {g m instances scope inner statement c}
    (h : read g m = some (instances, c))
    (s : remaining instances (SourceDraft.Scope.omitted inner) = some (SourceDraft.Scope.omitted scope))
    (checked : Checked c) (v : statement) : Claim g m instances scope inner statement :=
  ⟨v, s, c, h, checked⟩

end ContinuationStatementV11
