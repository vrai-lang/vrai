import TraceJoin

/-!
Experimental runtime boundary for the two F0019 exports. The theorems concern
the results of these decoders on the supplied bytes. Parsing and export are
outside the kernel guarantee. No correspondence with source text is assumed.
-/

namespace F0.V11.TraceWire
open TraceChanges

def parseBytes (bytes : ByteArray) : Except String Lean.Json :=
  match String.fromUTF8? bytes with
  | none => .error "invalid UTF-8"
  | some text => Lean.Json.parse text

def graphOf (bytes : ByteArray) : Except String Surface.Graph := do
  let j ← parseBytes bytes
  let g ← Surface.decodeGraph j
  unless Surface.encGraph g == j do throw "graph did not round-trip"
  return g

inductive Reply where
  | malformedGraph (why : String)
  | malformedTrace (why : String)
  | joined (outcome : TraceJoin.Outcome)
  deriving DecidableEq

/-- Consume both dumps at runtime. Only a complete decode reaches preparation
and only a supported plan reaches the budgeted search. -/
def run (source : ByteArray) (model : String) (traceBytes : ByteArray) (limit : Nat) : Reply :=
  match graphOf source with
  | .error why => .malformedGraph why
  | .ok g =>
    match parseBytes traceBytes with
    | .error why => .malformedTrace why
    | .ok j =>
      match Wire.decode j with
      | .error why => .malformedTrace why
      | .ok e => .joined (TraceJoin.joinTrace g model e limit)

theorem joined_input {source model traceBytes limit outcome}
    (h : TraceWire.run source model traceBytes limit = .joined outcome) :
    ∃ g j e, graphOf source = .ok g ∧ parseBytes traceBytes = .ok j ∧
      Wire.decode j = .ok e ∧ TraceJoin.joinTrace g model e limit = outcome := by
  unfold TraceWire.run at h
  split at h <;> try contradiction
  rename_i g hg
  split at h <;> try contradiction
  rename_i j hj
  split at h <;> try contradiction
  rename_i e he
  exact ⟨g, j, e, hg, hj, he, Reply.joined.inj h⟩

/-- Agreement for the exact chronological witness, relative to successful
decoding of the two inputs, without certifying parsing or export. -/
theorem found_agrees {source model traceBytes limit states}
    (h : TraceWire.run source model traceBytes limit = .joined (.searched (.found states))) :
    ∃ g j e, graphOf source = .ok g ∧ parseBytes traceBytes = .ok j ∧
      Wire.decode j = .ok e ∧ TraceChanges.check g model e states = .agrees := by
  obtain ⟨g, j, e, hg, hj, he, found⟩ := joined_input h
  exact ⟨g, j, e, hg, hj, he, TraceJoin.found_agrees found⟩

/-- Absence concerns clean candidates for this model and these decoded rows
after a completed search. Parsing and export remain external. -/
theorem noMatch_sound {source model traceBytes limit}
    (h : TraceWire.run source model traceBytes limit = .joined (.searched .noMatch)) :
    ∃ g j e plan, graphOf source = .ok g ∧ parseBytes traceBytes = .ok j ∧
      Wire.decode j = .ok e ∧ TraceChanges.prepare g model e = .ok plan ∧
      Bound g model plan.program.scope plan.program ∧ plan.envelope = e ∧
      TraceFrontier.frontier plan.program limit (TraceJoin.rows plan) = some [] ∧
      ¬ ∃ states, TraceInput.candidate plan.program plan.tests states = true := by
  obtain ⟨g, j, e, hg, hj, he, missed⟩ := joined_input h
  obtain ⟨plan, ready, empty, absent⟩ := TraceJoin.noMatch_sound missed
  obtain ⟨_, bound, same, _, _⟩ := TraceChanges.prepare_sound ready
  exact ⟨g, j, e, plan, hg, hj, he, ready, bound, same, empty, absent⟩

end F0.V11.TraceWire
