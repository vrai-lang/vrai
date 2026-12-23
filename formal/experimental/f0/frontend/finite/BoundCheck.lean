import CanonicalEngines
import ExpandedCheck

namespace Frontend.BoundFinite
open SourceSem F0.Canonical Finite

def policy := "canonical-finite/1"

-- Phase A is a diagnostic extension, never a second loader. The context,
-- ordered starts, transitions and coverage all come from the same read.
def selection (c : Context) : Expanded.Selection := ⟨c.plan,c.ctx,c.starts⟩

def boundedKeys (c : Context) : Bool :=
  match c.ctx.frame.bounded with
  | .gap (.construct "bounded table key" _) => true
  | _ => false

def standard (w : Witness) (c : Context) : Bool :=
  match w.failure with
  | none => closure w.states c
  | some f => trace w.states f c

def verify (g : Surface.Graph) (m : String) (scope : Coverage) (w : Witness) : Bool :=
  check g m scope fun c =>
    if boundedKeys c then Expanded.check (selection c) w
    else w.policy == policy && w.omitted == Expanded.omitted c.plan && standard w c

theorem canonical {g m scope w} (tag : w.policy = policy)
    (h : verify g m scope w = true) :
    match w.failure with
    | none => Safe g m scope
    | some f => Violation g m scope w.states f := by
  obtain ⟨c,b,ok⟩ := checked h
  have proof : standard w c = true := by
    split at ok
    · simp [Expanded.check,tag,policy,Expanded.policy] at ok
    · simp only [Bool.and_eq_true] at ok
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

-- A different conclusion is essential: SourceSem.diagnose returns a gap
-- on these very frames, so a range-aware proof cannot imply Canonical.Safe.
def TableResult (g : Surface.Graph) (m : String) (scope : Coverage) (w : Witness) : Prop :=
  ∃ c, Bound g m scope c ∧ boundedKeys c ∧ Expanded.Outcome (selection c) w

theorem table {g m scope w} (tag : w.policy = Expanded.policy)
    (h : verify g m scope w = true) : TableResult g m scope w := by
  obtain ⟨c,b,ok⟩ := checked h
  split at ok
  · exact ⟨c,b,by assumption,Expanded.sound ok⟩
  · simp [tag,policy,Expanded.policy] at ok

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
