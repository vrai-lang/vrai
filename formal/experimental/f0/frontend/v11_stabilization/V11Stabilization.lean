import V11Response

/-! A universal family of eventually-always state properties, in the
constrained semantics of V11Confined. Each instance may have its own
cutoff. A verdict also requires defined answers before the cutoff. -/
namespace F0.V11.Stabilization
open Surface SourceSem Frontend Loading

structure Rule where
  table : Prog
  values : List (List V)
  goal : Core

def Rule.test (r : Rule) (us : List V) (v : V) : Res V :=
  eval r.table budget (v :: us) r.goal

structure Holds (c : ConfinedContext) (r : Rule) : Prop where
  safe : c.refined.Safe
  begins : ∃ v ∈ c.base.starts, c.context.lets none v = .ok true
  answers : ∀ v, c.context.Within v → c.fairness.Answers v ∧
    ∀ us ∈ r.values, ∃ b, r.test us v = .ok (.bool b)
  closed : ∀ v, c.context.Within v → c.Continues v
  stable : ∀ σ, c.context.Behaves σ → c.fairness.Fair σ → ∀ us ∈ r.values,
    ∃ n, ∀ m, n ≤ m → r.test us (σ m) = .ok (.bool true)

def read (g : Graph) (m : String) (c : ConfinedContext) (k : Occurrence) : Option Rule := do
  let some (_, .unsupported _) := c.standings.find? (·.1 == k) | none
  let (plan, _) ← (prepare g m).toOption
  let qs ← (queries plan).toOption
  let q ← qs.find? (·.at_ == k)
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let (_, o, .mk (.quant .all bs (.mk [] body _)) _) ← Recurrence.peel env elabFuel 0 "" q.written | none
  let tail ← Recurrence.unaryCall "eventually" body
  let test ← Recurrence.unaryCall "always" tail
  let (names, domains, ls) ← (domainsOf { env with owner := o } [] bs).toOption
  guard (!names.isEmpty && names.Nodup)
  let p ← Response.predicate env o state ls test
  let t ← (link env ((p :: domains).flatMap (coreCalls budget))).toOption
  let t := { t with defs }
  let .ok uss := expand t domains [] | none
  guard (!uss.isEmpty)
  return ⟨t, uss, p⟩

def Claim (g : Graph) (m : String) (scope : F0.Canonical.Coverage) (k : Occurrence) : Prop :=
  ∃ c r, BoundQ g m scope c ∧ read g m c k = some r ∧ Holds c r

end F0.V11.Stabilization
