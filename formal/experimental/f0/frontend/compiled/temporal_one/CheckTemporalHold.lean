import TemporalEvidence
import TemporalStatementV11

namespace F0.V11.Compiled.Temporal

open Surface (Graph)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def single : List (Occurrence × AskedT) → Option (Occurrence × List Part)
  | [(k, .selected parts)] => some (k, parts)
  | _ => none

-- Bound the exponential vector enumeration before begins or arcs is run.
def withinLimit (c : TemporalContext) (k : Occurrence) : Bool :=
  match c.at_ k with
  | none => false
  | some j => decide ((c.product j).bodies.length ≤ 8)

-- Only diagnose a failed proves. This path cannot return a verdict.
def failure (c : TemporalContext) (k : Occurrence) (e : Evidence) : String :=
  match c.at_ k with
  | none => "occurrence"
  | some j =>
    let x := c.product j
    if !e.states.every (c.answered j) then "answers"
    else if !closes c e.states e.cert.ways then "continuations"
    else if !x.begins e.cert.nodes j.form.plain then "initial product"
    else if x.arcs e.cert.nodes ≠ some e.cert.arcs then "arcs"
    else "emptiness"

/-- The state scope still excludes the temporal settings. Only the outer
statement can discharge them, with the original answers and no open duty. -/
def checkTemporalHold (g : Graph) (m : String) (bytes : ByteArray) : Except String Occurrence :=
  match decode bytes with
  | .error why => .error why
  | .ok e =>
    match readT g m with
    | .error _ => .error "readT"
    | .ok c =>
      match single c.standings with
      | none => .error "selection"
      | some (k, parts) =>
        if TemporalStatementV11.describes g m .Full [] none [] [(k, .selected parts)]
            c.base.scope (.holds [k]) = true then
          if (c.refined.steps.context.constraints.isEmpty && c.refined.steps.properties.isEmpty &&
              c.refined.refined.isEmpty && !c.base.starts.isEmpty) = true then
            if c.base.starts.all e.states.has = true then
              if clean c.base e.states e.states = true then
                if (opensAll c.refined && e.states.every (goodR c.refined e.states)) = true then
                  if withinLimit c k = true then
                    if proves c k e.states e.cert = true then .ok k
                    else .error (failure c k e)
                  else .error "product limit"
                else .error "refinement"
              else .error "clean"
            else .error "initial coverage"
          else .error "base duties"
        else .error "scope"

theorem checkTemporalHold_sound {g m bytes k}
    (ok : checkTemporalHold g m bytes = .ok k) :
    ∃ parts, TemporalStatementV11.Claim g m .Full [] none [] [] [(k, .selected parts)] (.holds [k]) := by
  unfold checkTemporalHold at ok
  split at ok <;> try contradiction
  rename_i e _
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i place parts _
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i base
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i body
  split at ok <;> try contradiction
  rename_i refines
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i checked
  cases ok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at base
  have bound : BoundT g m c.base.scope c := ⟨rd, rfl⟩
  have both := Bool.and_eq_true_iff.mp refines
  have safe := closedT bound base.1.1 starts body both.1 both.2 checked
  have h := TemporalStatementV11.claim desc safe
  rw [(TemporalStatementV11.recover_full h).2] at h
  exact ⟨parts, h⟩

end F0.V11.Compiled.Temporal
