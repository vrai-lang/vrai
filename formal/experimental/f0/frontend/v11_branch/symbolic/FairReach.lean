import V11Past

/-! Experimental single-property question. This statement depends only on the readers and
semantics. A run hitting the predicate counts only if it is fair, even after the hit.
The bound counts changes up to the hit. An unrelated state with no fair continuation is
allowed (unlike the closure required for ordinary linear-time properties). -/

namespace F0.V11.FairReach
open Surface SourceSem Frontend Loading

structure Question where
  context : TemporalContext
  place : Occurrence
  table : Prog
  atom : Nat
  bound : Option Nat

/-- Only a root fair existential, with one state predicate. Reuse the temporal reader for
named formulas and inline predicates. A closer bound replaces the surrounding one. -/
def parse (env : Env) (state : Nat) : Nat → Nat → Option Nat → String → Expr → M (Option Nat × Nat × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, depth, limit, owner, .mk kind s =>
    if Nat.blt namedDepth depth then no "formula depth" s else
    match kind with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, body) => parse env state n (depth + 1) limit o body
      | none => no "temporal formula" s
    | .block (.mk [] e _) => parse env state n depth limit owner e
    | .within k (.mk [] e _) => parse env state n depth (some k) owner e
    | .call (.mk (.path p) _) args => do
      let [op] := p.segments | no "path operator" s
      unless op.text == "possibly_fair" do no "path operator" s
      let [arg] ← plain args s | no "one argument" s
      let (.atom i, extra) ← formula env state n depth owner [] arg | no "state predicate" s
      pure (limit, i, extra)
    | _ => no "fair reachability" s

/-- No constraint, symmetry or unread fairness can fall back to empty fairness. In all
three cases 'answers' gives a different status. Leave mixed requests to other readers. -/
def readQuestion (g : Graph) (m : String) : Option Question := do
  let .ok c := readT g m | none
  let .ok (_, [⟨q, .unsupported _, _⟩]) := answers g m | none
  let .ok (plan, _) := prepare g m | none
  let .ok none := listing plan m | none
  let .ok [] := requests g m | none
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let .ok (limit, i, extra) := parse env state elabFuel 0 none "" q.written | none
  let .ok t := link { env with funcs := env.funcs ++ extra } [(false, i)] | none
  pure ⟨c, q.at_, { t with defs }, i, limit⟩

abbrev Question.program (q : Question) := q.context.base
abbrev Question.fair (q : Question) := q.context.fairness
def Question.test (q : Question) (v : V) : Res Bool :=
  JudgedT.truth ⟨q.place, q.table, .atom q.atom⟩ q.atom v

def Question.Answers (q : Question) (v : V) : Prop :=
  (∃ b, q.test v = .ok b) ∧ ∀ k ∈ q.fair.clauses, ∃ ws, q.fair.changes k v = .ok ws

def Question.Hit (q : Question) (v : V) : Prop :=
  ∃ σ : Nat → V, σ 0 = v ∧ q.program.Runs σ ∧ q.fair.Fair σ ∧
    ∃ n, (∀ k, q.bound = some k → changed σ 0 n ≤ k) ∧ q.test (σ n) = .ok true

/-- This concerns the specified property only. No ledger or whole-model coverage claim. -/
def Claim (g : Graph) (m : String) (place : Occurrence) (result : Bool) : Prop :=
  ∃ q : Question, readQuestion g m = some q ∧ q.place = place ∧ q.program.starts ≠ [] ∧ q.program.Safe ∧
    (∀ v, Reached q.program v → q.Answers v) ∧
    (result = true ↔ ∀ v ∈ q.program.starts, q.Hit v)

end F0.V11.FairReach
