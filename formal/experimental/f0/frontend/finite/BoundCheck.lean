import CanonicalEngines
import ExpandedCheck

namespace Frontend.BoundFinite
open SourceSem F0.Canonical Finite

def policy := "canonical-finite/1"

def standard (w : Witness) (c : Context) : Bool :=
  match w.failure with
  | none => closure w.states c
  | some f => trace w.states f c

def verify (g : Surface.Graph) (m : String) (scope : Coverage) (w : Witness) : Bool :=
  check g m scope fun c =>
    w.policy == policy && w.omitted == Expanded.omitted c.plan && standard w c

theorem canonical {g m scope w}
    (h : verify g m scope w = true) :
    match w.failure with
    | none => Safe g m scope
    | some f => Violation g m scope w.states f := by
  obtain ⟨c,b,ok⟩ := checked h
  have proof : standard w c = true := by
    simp only [Bool.and_eq_true] at ok
    exact ok.2
  have test : check g m scope (standard w) = true := by
    simp [check,b.1,b.2,proof]
  unfold standard at test
  split
  · rename_i eq
    simp only [eq] at test
    exact finiteSafe test
  · rename_i f eq
    simp only [eq] at test
    exact finiteViolation test

def wrongScope : Coverage → Coverage
  | .full => .projected [] []
  | .projected .. => .full

def controls (g : Surface.Graph) (m : String) (scope : Coverage) (w : Witness) : Bool :=
  let accepts := verify g m scope
  !verify g m (wrongScope scope) w &&
  (match scope with
    | .projected xs (_::_) => !verify g m (.projected xs []) w
    | _ => true) &&
  !accepts {w with policy := "invalid"} &&
  match w.failure with
  | none => !accepts {w with states := w.states.take (if w.states.length > 1 then 1 else 0)}
  | some f =>
    !accepts {w with states := w.states.dropLast} &&
    !accepts {w with failure := some (if f == .predicateFalse 0 then .predicateFalse 1 else .predicateFalse 0)}

end Frontend.BoundFinite
