import Integrated
import SemCheck

namespace Frontend.Finite
open SourceSem

-- Bind the exact excluded setting names and canonical positions to every result.
def exclusions (p : SafetyProjection) : List (String × Nat) :=
  p.metadata.excluded.map fun
    | (.set k .., i) => (k.text, i)
    | (_, i) => ("?", i)

structure Witness where
  omitted : List (String × Nat)
  states : List Val
  failure : Option Failure

def verify (g : Surface.Graph) (m : String) (w : Witness) : Bool :=
  match Integrated.read g m with
  | .error _ => false
  | .ok p => decide (exclusions p = w.omitted) &&
    match w.failure with
    | none => checkSafe p.graph m w.states
    | some f => checkViolation p.graph m w.states f

def Result (g : Surface.Graph) (m : String) (w : Witness) : Prop :=
  ∃ linked canonical p, Integrated.modules g m = .ok linked ∧
    Integrated.models linked m = .ok canonical ∧ project canonical m = .ok p ∧
    exclusions p = w.omitted ∧ (w.omitted = [] → p.graph = canonical) ∧
    match w.failure with
    | none => Safe p.graph m
    | some f => Violation p.graph m w.states f

theorem sound {g m w} (ok : verify g m w = true) : Result g m w := by
  unfold verify at ok
  split at ok <;> try contradiction
  · rename_i p h
    simp only [Bool.and_eq_true] at ok
    obtain ⟨eq, checked⟩ := ok
    obtain ⟨linked, canonical, hl, hc, hp⟩ := pipeline_success h
    have omitted := of_decide_eq_true eq
    refine ⟨linked, canonical, p, hl, hc, hp, omitted, ?_, ?_⟩
    · intro empty
      apply Frontend.identity hp
      simpa only [exclusions, List.map_eq_nil_iff] using omitted.trans empty
    split at checked
    · exact checkSafe_sound checked
    · exact checkViolation_sound checked

-- On safe inputs, retain only the initial BFS head. On counterexamples,
-- sever the path to its start and independently falsify the diagnostic.
def controls (g : Surface.Graph) (m : String) (w : Witness) : Bool :=
  match w.failure with
  | none => !verify g m { w with states := w.states.take (if w.states.length > 1 then 1 else 0) }
  | some f =>
    let wrong := match f with
      | .predicateFalse i => Failure.predicateFalse (i+1)
      | .predicateFault i => .predicateFault (i+1)
      | _ => .predicateFalse 0
    !verify g m { w with states := w.states.dropLast } &&
      !verify g m { w with failure := some wrong }

end Frontend.Finite
