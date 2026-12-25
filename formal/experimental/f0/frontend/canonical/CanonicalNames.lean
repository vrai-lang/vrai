import CanonicalQuote
import CanonicalEngines

/-! Two declarations share a bare name. Each refused source below violates its
invariant in the engine. The reader before this check proved all six `Safe`.
Run `names.py` first. -/
namespace F0.Canonical.Names
open Surface SourceSem
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def NoVerdict (g : Graph) (m : String) : Prop :=
  (∀ s, ¬ Safe g m s) ∧ ∀ s tr f, ¬ Violation g m s tr f

theorem noVerdict {g m why} (h : refusal g m = some why) : NoVerdict g m := by
  have none : ∀ s c, ¬ Bound g m s c := by
    intro s c b
    simp [refusal, b.1] at h
  exact ⟨fun s ⟨c,b,_⟩ => none s c b, fun s _ _ ⟨c,b,_⟩ => none s c b⟩

def types : Graph := inputGraph% "names/types.json"
theorem typesRefused : refusal types "shared" = some "ambiguous name" := by decide +kernel
theorem typesNone : NoVerdict types "shared" := noVerdict typesRefused

/-- Without the check the same input has one clean state that steps to itself,
so the check alone prevents a `Safe` proof. -/
def unguarded (g : Graph) (m : String) : Bool :=
  match Loading.prepare g m with
  | .error _ => false
  | .ok p => match Loading.loadPlanWith elaborate p m with
    | .ready ctx [v] =>
      let c : Context := ⟨p,m,ctx,[v]⟩
      decide (c.edges v = [v] ∧ c.diagnostic v = .ok none)
    | _ => false
theorem needed : unguarded types "shared" = true := by decide +kernel

def linked : List Graph := [inputGraph% "names/method.json", inputGraph% "names/call.json",
  inputGraph% "names/binding.json", inputGraph% "names/branch.json"]
theorem linkedRefused : ∀ g ∈ linked,
    refusal g "shared" = some "modules: ambiguous constructor Cs" := by decide +kernel
theorem linkedNone : ∀ g ∈ linked, NoVerdict g "shared" :=
  fun g h => noVerdict (linkedRefused g h)

def constant : Graph := inputGraph% "names/constant.json"
theorem constantRefused : refusal constant "shared" = some "modules: ambiguous name Cs" := by
  decide +kernel
theorem constantNone : NoVerdict constant "shared" := noVerdict constantRefused

-- A shared name whose declared type is known still resolves by that type.
def start : Val := .record "State" ["mine","other"]
  (.cons (.ctor "Pc" 0 .nil) (.cons (.ctor "names/labels.spock#Pc" 1 .nil) .nil))
theorem typed : Violation (inputGraph% "names/typed.json") "shared" .full [start]
    (.predicateFalse 0) := finiteViolation (by decide +kernel)
theorem holds : Safe (inputGraph% "names/holds.json") "shared" .full :=
  finiteSafe (states := [start]) (by decide +kernel)

end F0.Canonical.Names
