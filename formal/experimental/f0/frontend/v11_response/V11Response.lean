import V11Recurrence

/-!
# Experimental constrained response

A conjunction of universally quantified leads_to requests. Each pair of
state predicates shares the same tuple of bound values and the same model
fairness. Bindings are expanded by the domain semantics of V11FairRefine.
-/

namespace F0.V11.Response
open Surface SourceSem Frontend Loading

structure Request where
  table : Prog
  values : List V
  trigger : Core
  goal : Core

def Request.test (q : Request) (p : Core) (v : V) : Res Bool :=
  match eval q.table budget (v :: q.values) p with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "response predicate")
  | .fault => .fault
  | .gap g => .gap g

def Request.Owed (q : Request) (σ : Nat → V) : Prop :=
  ∀ n, q.test q.trigger (σ n) = .ok true → ∃ m, n ≤ m ∧ q.test q.goal (σ m) = .ok true

structure Holds (c : ConfinedContext) (qs : List Request) : Prop where
  safe : c.refined.Safe
  begins : ∃ v ∈ c.base.starts, c.context.lets none v = .ok true
  answers : ∀ v, c.context.Within v → c.fairness.Answers v ∧ ∀ q ∈ qs,
    (∃ b, q.test q.trigger v = .ok b) ∧ ∃ b, q.test q.goal v = .ok b
  closed : ∀ v, c.context.Within v → c.Continues v
  owed : ∀ σ, c.context.Behaves σ → c.fairness.Fair σ → ∀ q ∈ qs, q.Owed σ

private def predicate (env : Env) (o : String) (state : Nat) (ls : Locals) (e : Expr) : Option Core := do
  let one := fun (x : Ident) t ret body s => do
    let _ ← (inlined env state o x t ret body s).toOption
    guard (!ls.any (·.1 == x.text))
    let (p, .bool) ← ((elaborator elabFuel { env with owner := o }).inf
      ((x.text, .data state) :: ls) (some .bool) body).toOption | none
    pure p
  match e with
  | .mk (.closure [.mk x t _] body) s => one x (some t) none body s
  | .mk (.lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body) s => one x t ret body s
  | _ => none

private def requests (env : Env) (defs : Defs) (state : Nat) : Nat → Nat → String → Expr → Option (List Request)
  | 0, _, _, _ => none
  | n + 1, d, owner, written => do
    let (d, o, e) ← Recurrence.peel env elabFuel d owner written
    match e with
    | .mk (.binary .and a b) _ =>
      let l ← requests env defs state n d o a
      let r ← requests env defs state n d o b
      pure (l ++ r)
    | .mk (.quant .all bs (.mk [] (.mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk none a, .mk none b]) _) _)) _ =>
      guard (f.text == "leads_to")
      let (names, domains, ls) ← (domainsOf { env with owner := o } [] bs).toOption
      guard (!names.isEmpty && names.Nodup)
      let p ← predicate env o state ls a
      let q ← predicate env o state ls b
      let t ← (link env ((p :: q :: domains).flatMap (coreCalls budget))).toOption
      let t := { t with defs }
      let .ok uss := expand t domains [] | none
      guard (!uss.isEmpty)
      pure (uss.map fun us => ⟨t, us, p, q⟩)
    | _ => none

def read (g : Graph) (m : String) (c : ConfinedContext) (k : Occurrence) : Option (List Request) := do
  let some (_, .unsupported _) := c.standings.find? (·.1 == k) | none
  let (plan, _) ← (prepare g m).toOption
  let qs ← (queries plan).toOption
  let q ← qs.find? (·.at_ == k)
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  requests env defs state elabFuel 0 "" q.written

def Claim (g : Graph) (m : String) (scope : F0.Canonical.Coverage) (k : Occurrence) : Prop :=
  ∃ c qs, BoundQ g m scope c ∧ read g m c k = some qs ∧ Holds c qs

end F0.V11.Response
