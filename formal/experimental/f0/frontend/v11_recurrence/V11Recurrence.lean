import V11Confined

/-!
# Experimental constrained recurrence

Read a universally quantified family of eventually-always step predicates implying
an always-eventually state predicate. In the antecedent each instance gets its own
cutoff. As in spock_engine/live.rs, a stutter satisfies a step predicate under
always. On a changing pair, steps_to tests the actual target against raw action
results. The actions below use the fairness expansion machinery only for binding
and evaluation. They add no clauses to the fairness of the model.

This statement extends neither readQ nor the counted claims.
-/

namespace F0.V11.Recurrence
open Surface SourceSem Frontend Loading

structure Rule where
  guards : Fairness
  goal : JudgedT
  atom : Nat

def Rule.Assumes (r : Rule) (σ : Nat → V) : Prop :=
  ∀ k ∈ r.guards.clauses, ∃ n, ∀ m, n ≤ m →
    σ (m + 1) = σ m ∨ r.guards.Takes k (σ m) (σ (m + 1))

structure Rule.Holds (r : Rule) (c : ConfinedContext) : Prop where
  safe : c.refined.Safe
  begins : ∃ v ∈ c.base.starts, c.context.lets none v = .ok true
  answers : ∀ v, c.context.Within v → c.fairness.Answers v ∧ r.guards.Answers v ∧
    ∃ b, r.goal.truth r.atom v = .ok b
  closed : ∀ v, c.context.Within v → c.Continues v
  owed : ∀ σ, c.context.Behaves σ → c.fairness.Fair σ → r.Assumes σ →
    ∀ n, ∃ m, n ≤ m ∧ r.goal.truth r.atom (σ m) = .ok true

/-- Follow named formulas and empty blocks without losing the owner or nesting depth. -/
def peel (env : Env) : Nat → Nat → String → Expr → Option (Nat × String × Expr)
  | 0, _, _, _ => none
  | n + 1, d, o, e => do
    guard (d ≤ namedDepth)
    match e with
    | .mk (.block (.mk [] a _)) _ => peel env n d o a
    | .mk (.path p) _ | .mk (.call (.mk (.path p) _) []) _ =>
      guard (!p.segments.any (otherOperators.contains ·.text))
      let (owner, a) ← formulaAt env "Temporal" p
      peel env n (d + 1) owner a
    | _ => pure (d, o, e)

def unaryCall (op : String) : Expr → Option Expr
  | .mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk none e]) _ => if f.text == op then some e else none
  | _ => none

private def localName : Expr → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

private def unbrace : Expr → Expr
  | .mk (.block (.mk [] e _)) _ => e
  | e => e

/-- Only direct calls on the source state with bound arguments. In particular
the target cannot be captured, read by the action, or replaced by another term. -/
private def actionOf (env : Env) (state : Nat) (names : List String) (ls : Locals)
    (x y : Ident) (body : Expr) (explicit : Bool) : Option Act := do
  guard (x.text != y.text && !names.contains x.text && !names.contains y.text)
  let test ← match unbrace body with
    | .mk (.binary .or (.mk (.binary .eq a b) _) e) _ => do
      let i ← localName a
      let j ← localName b
      guard ((i == x.text && j == y.text) || (j == x.text && i == y.text))
      pure e
    | e => if explicit then none else pure e
  let .mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk none a, .mk none t]) _ := test | none
  guard (f.text == "steps_to" && localName t == some y.text)
  let .mk (.method recv _ args) s := a | none
  guard (localName recv == some x.text)
  let params ← (plain args s).toOption
  guard (params.all fun p => (localName p).any names.contains)
  let some (act, ty) ← ((elaborator elabFuel env).action? env ((x.text, .data state) :: ls) a).toOption | none
  guard (sameTy depth ty (.data state))
  pure act

private def guardsOf (env : Env) (defs : Defs) (state d pos : Nat) (owner : String) (lhs : Expr) (explicit : Bool) :
    Option Fairness := do
  let (_, o, .mk (.quant .all bs (.mk [] e _)) _) ← peel env elabFuel d owner lhs | none
  let (names, domains, ls) ← (domainsOf { env with owner := o } [] bs).toOption
  guard (!names.isEmpty && names.Nodup)
  let pred ← unaryCall "always" (← unaryCall "eventually" e)
  let check := fun (x y : Ident) t u ret body s => do
    let _ ← (inlinedStep env state o x y t u ret body s).toOption
    actionOf { env with owner := o } state names ls x y body explicit
  let act ← match pred with
    | .mk (.closure [.mk x t _, .mk y u _] body) s => check x y (some t) (some u) none body s
    | .mk (.lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _, .mk (.mk (.path ⟨[y], _⟩) _) u _] ret body) s =>
      check x y t u ret body s
    | _ => none
  let fam : Family := ⟨false, names, domains, act⟩
  let t ← (link env fam.roots).toOption
  let is ← (instancesFrom { t with defs } pos 0 [fam]).toOption
  guard (!is.isEmpty)
  pure (expansionOn { t with defs } pos [fam] is).fairness

/-- Only a property left unsupported by the confined reader. Its other
refusals (including symmetry, fairness views and empty clauses) still apply. -/
def readWith (explicit : Bool) (g : Graph) (m : String) (c : ConfinedContext) (k : Occurrence) : Option Rule := do
  let some (_, .unsupported _) := c.standings.find? (·.1 == k) | none
  let (plan, _) ← (prepare g m).toOption
  let qs ← (queries plan).toOption
  let q ← qs.find? (·.at_ == k)
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let (d, o, .mk (.binary .implies lhs rhs) _) ← peel env elabFuel 0 "" q.written | none
  let guards ← guardsOf env defs state d k.position o lhs explicit
  let (.always (.eventually (.atom i)), extra) ← (formula env state elabFuel d o [] rhs).toOption | none
  let t ← (link { env with funcs := env.funcs ++ extra } [(false, i)]).toOption
  pure ⟨guards, ⟨k, { t with defs }, .always (.eventually (.atom i))⟩, i⟩

def readRule := readWith false

def Claim (g : Graph) (m : String) (scope : F0.Canonical.Coverage) (k : Occurrence) : Prop :=
  ∃ c r, BoundQ g m scope c ∧ readRule g m c k = some r ∧ r.Holds c

end F0.V11.Recurrence
