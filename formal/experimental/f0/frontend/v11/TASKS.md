# Step properties: the API for 11A and 11C

Experimental and unsigned. The names below are the published contract. `V11Step` and `V11StepCert` are in
namespace `F0.V11`, and the claim is in `StepStatementV11`. No existing Lean file changed, and
`SourceSem.Failure` has no new constructor.

## Types (`V11Step.lean`)

```lean
structure Edge where  source : V;  target : V
inductive StepFailure where
  | stepPropertyFalse (slot : Nat)
  | stepPropertyFault (slot : Nat)
structure Listing where  position : Nat;  names : List String
structure StepProperty where  slot : Nat;  name : String;  pred : Nat
structure StepContext where
  context : Context          -- exactly what readC gives
  table : Program            -- the same model with the properties loaded
  setting : Option Listing
  properties : List StepProperty

def readS (g : Graph) (m : String) : Except Refusal StepContext
def StepContext.judge (s : StepContext) (e : Edge) : Res (Option StepFailure)
def SafeS (g : Graph) (m : String) (scope : Coverage) : Prop
def ViolationS (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : StepFailure) : Prop
```

`slot` is the place in the `step_properties` list, from 0. It is not a slot of `SourceSem.Failure`.
`judge` gives `.ok none` for a step that holds or stutters, `.ok (some f)` for one that fails, and `.gap`
for no verdict. It never gives `.fault`.

## The failure witness

A trace has its last state first. `s.Violation (w :: v :: before) f` is `s.Witness before ⟨v, w⟩ f`:

| Field | Asks |
|---|---|
| `path`, `admitted`, `clean` | `v :: before` is a path from a start, the constraints admit all of it, and no state on it fails |
| `quiet` | no earlier step fails a property |
| `raw` | `w` is a successor of `v`, before any constraint |
| `settled` | the constraints answer true or false about `w`, and `w` breaks no invariant |
| `fails` | `s.judge ⟨v, w⟩ = .ok (some f)` |

So `Context.passes` holds of the trace without `w`, and may be false with it.

## Theorems

```lean
theorem readS_context : readS g m = .ok s → readC g m = .ok s.context
theorem safeC_of_safeS : SafeS g m scope → SafeC g m scope
theorem safeS_of_safeC (bound : BoundS g m scope s) (states : SafeC g m scope) (steps : s.Holds) :
    SafeS g m scope
theorem safeS_free (free : StepFree g m) : SafeS g m scope ↔ SafeC g m scope
theorem violationS_free (free : StepFree g m) : ¬ ViolationS g m scope tr f
theorem exclusiveS (safe : SafeS g m scope) : ¬ ViolationS g m scope' tr f
theorem exclusiveS_state (safe : SafeS g m scope) : ¬ ViolationC g m scope' tr f
theorem StepStatementV11.claim_free (free : StepFree g m) :
    Claim g m scope ks ps pending out ↔
      ps = none ∧ ∃ o, out = lift o ∧ SourceStatementV11.Claim g m scope ks pending o
theorem StepStatementV11.claim_exclusive (a : Claim g m scope ks ps pending .safe)
    (b : Claim g m scope' ks' ps' pending' out) : out = .safe
```

## 11A: symbolic induction

Keep the `SafeC` proof as it is. Add the steps, with the same invariant `I`:

```lean
theorem StepContext.holds_within (I : V → Prop) (inside : ∀ v, s.context.Within v → I v)
    (step : ∀ v, I v → ∀ w ∈ s.context.base.edges v, s.judge ⟨v, w⟩ = .ok none) : s.Holds
```

Then `safeS_of_safeC bound states steps`. `step` ranges over raw successors, so it also covers those that a
constraint excludes.

## 11C: certificates, search and the CLI

- Quote with `steps% "graph.json" "model"`, and bind it with
  `BoundS g m scope s := ⟨kernel_rfl%, kernel_rfl%⟩`. The scope is that of the state semantics, so it still
  lists `step_properties`.
- Safe: `safeS bound states inside steps`. `states` is the `SafeC` proof. `inside` is `insideC first body`
  for a `closedC` tree, or `inside starts body` for a `closed_safe` one. `steps : Held s all` is
  `all.every s.heldAt = true`, and `Held.node` joins the parts of a split certificate.
- Violation: `violationS bound (h : brokenS s tr f = true)`.
- Claim: `StepStatementV11.claim (coverage := scope) kernel_rfl% proof`, with outcome `.safe`,
  `.violation` or `.stepViolation`. If a model sets the property, report this claim and not the first one.
- For an engine trace, `PropertyViolated` has the target last, as here. The trace of a property that faults
  stops at the source, so the target must be found among its successors.

Not done here: the search, the certificate format, the CLI and the ledger neither propose nor carry a
`StepFailure`. `p1_step.json` is the list of files to sign for the new claim.
