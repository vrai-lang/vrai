import CheckTemporalHold

namespace F0.V11.Compiled.Temporal

open Surface (Graph)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

-- A hold starts with the tree tag 0 or 1. A loop carries a redundant
-- occurrence, an initial-first vector of states and the index to go back to.
def loopTag : Nat := 2

def decodeLoop (bytes : ByteArray) : Except String (Occurrence × Loop V) := do
  if bytes.size > maxBytes then throw "bytes"
  let (tag, c) ← octet ⟨bytes, 0, maxUnits⟩
  if tag != loopTag then throw "loop tag"
  let (pos, c) ← number maxDigits c
  let (idx, c) ← number maxDigits c
  let (states, c) ← vectorOf (value maxDepth) c
  let (back, c) ← number maxDigits c
  if c.pos != bytes.size then throw "trailing"
  if states.isEmpty then throw "empty loop"
  let some l := Loop.of states (.back back) | throw "return index"
  return (⟨pos, idx⟩, l)

-- Diagnostics only after brokenT rejects. The last pair includes the return edge.
def loopFailure (c : TemporalContext) (k : Occurrence) (l : Loop V) : String :=
  match c.at_ k with
  | none => "occurrence"
  | some j =>
    if !mem (l.run 0) c.base.starts then "start"
    else if !l.states.all (legal.good' c.base) then "state"
    else if !l.steps.states.all (fun e => c.base.goes e.1 e.2) then "edge"
    else if !l.steps.states.all (fun e => c.still e.1 e.2) then "step"
    else if !l.states.all (c.answered j) then "answers"
    else if !c.fairly l then "fairness"
    else "property"

/-- Only the source can select the question. Keep the complete decoded
witness, including repeated states and the boundary between stem and cycle. -/
def checkTemporalLoop (g : Graph) (m : String) (bytes : ByteArray) :
    Except String (Occurrence × Loop V) :=
  match decodeLoop bytes with
  | .error why => .error why
  | .ok (proposed, l) =>
    match readT g m with
    | .error _ => .error "readT"
    | .ok c =>
      match single c.standings with
      | none => .error "selection"
      | some (k, parts) =>
        if proposed = k then
          if TemporalStatementV11.describes g m .Full [] none [] [(k, .selected parts)]
              c.base.scope (.refuted k l) = true then
            if c.refined.steps.context.constraints.isEmpty && c.refined.steps.properties.isEmpty &&
                c.refined.refined.isEmpty && !c.base.starts.isEmpty then
              if brokenT c k l = true then .ok (k, l)
              else .error (loopFailure c k l)
            else .error "base duties"
          else .error "scope"
        else .error "occurrence"

theorem checkTemporalLoop_sound {g m bytes k l}
    (ok : checkTemporalLoop g m bytes = .ok (k, l)) :
    decodeLoop bytes = .ok (k, l) ∧
    ∃ parts, TemporalStatementV11.Claim g m .Full [] none [] [] [(k, .selected parts)] (.refuted k l) := by
  unfold checkTemporalLoop at ok
  split at ok <;> try contradiction
  rename_i proposed witness decoded
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i place parts _
  split at ok <;> try contradiction
  rename_i same
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i checked
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
  have bound : BoundT g m c.base.scope c := ⟨rd, rfl⟩
  have h := TemporalStatementV11.claim desc (violationT bound checked)
  rw [(TemporalStatementV11.recover_full h).2] at h
  rw [same] at decoded
  exact ⟨decoded, parts, h⟩

theorem checkTemporal_exclusive {g m hold loop k l}
    (a : checkTemporalHold g m hold = .ok k)
    (b : checkTemporalLoop g m loop = .ok (k, l)) : False := by
  obtain ⟨_, holds⟩ := checkTemporalHold_sound a
  obtain ⟨_, _, fails⟩ := checkTemporalLoop_sound b
  exact TemporalStatementV11.claim_exclusive holds List.mem_cons_self fails

end F0.V11.Compiled.Temporal
