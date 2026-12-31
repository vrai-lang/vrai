import ConfinedLoopSearch
import Surface.Json

-- No import of the hand-written loops. Only the parser export and the
-- requested model cross into search. Expectations are checked afterwards.
namespace F0.V11.Compiled.ConfinedLoop.Search.Controls
open Surface (Graph)

def graph (file : String) : IO Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)

def accepted (g : Graph) (m : String) (position : Nat) (filters : List Label)
    (omitted : List SourceDraft.Setting := []) : IO Evidence := do
  let ⟨_, r⟩ ← IO.ofExcept ((search g m).mapError reprStr)
  let s := view r
  let report := describe r
  unless decide (s.evidence.filters = filters) && decide (s.omitted = omitted) &&
      decide (s.evidence.place = ⟨position, 0⟩) &&
      report.contains s!"filters={reprStr filters} omitted={reprStr omitted}" do
    throw (IO.userError s!"{m}: wrong scope or target {report}")
  IO.println s!"AUTO {m} {report}"
  return s.evidence

def noLoop (g : Graph) (m : String) : IO Unit := do
  match search g m with
  | .error .noLoop => IO.println s!"AUTO {m} refused noLoop"
  | .error why => throw (IO.userError s!"{m}: expected noLoop, got {repr why}")
  | .ok ⟨_, r⟩ => throw (IO.userError s!"{m}: unexpected {describe r}")

-- confined.spock:55-70. The only raw action goes to 1, excluded by zero.
-- The stand at 0 breaks the property but is unfair. Filtering enabledness
-- would make BOTH the proposer and the checker accept this same loop.
def excluded (g : Graph) (m : String) (e : Evidence) : IO Unit := do
  let .loop path := e.witness | throw (IO.userError "expected a loop")
  let .ok c := readQ g m | throw (IO.userError "unreadable model")
  let [k] := c.fairness.clauses | throw (IO.userError "missing fairness")
  let .ok [w] := c.fairness.changes k path.head | throw (IO.userError "raw action missing")
  unless w.same (.con 0 [.int 1]) && (onward c.context path.head).isEmpty do
    throw (IO.userError "expected enabled move with no in-filter successor")
  noLoop g m
  match check g m e with
  | .error .fairness => IO.println s!"AUTO {m} replay refused fairness"
  | _ => throw (IO.userError "expected unfiltered fairness refusal")

def controls : IO Unit := do
  let g ← graph "confined.spock"
  let cut := fun name => (("constraints", 2), name)
  -- Ordinary Spock exits 13 for these three, 0 for circles (104-122).
  let e ← accepted g "stutters" 3 [cut "zero"]
  excluded g "unfair" e
  let _ ← accepted g "alone" 4 [cut "low"]
  let _ ← accepted g "circles_unfair" 4 [cut "inside"]
  noLoop g "circles"
  let extra ← graph "extra.spock"
  excluded extra "strong_exit" e
  -- Ordinary exits 13 on gets_to_two. One open property keeps the slots.
  let _ ← accepted extra "two_cuts" 4 [cut "inside", cut "low", (("step_constraints", 5), "forward")]
    [("fairness", 3), ("properties", 4)]
  pure ()

-- Corpus rows are identifiers for reporting, never inputs to the proposer.
-- replicated_log.spock:204-253. Ordinary exits 13 on State::convergence
-- for 241-244, and 0 on the adjacent four models.
def corpus : IO Unit := do
  let requests ← IO.FS.lines "requests.tsv"
  unless requests.size == 294 do throw (IO.userError "expected 294 requests")
  for (line, i) in requests.toList.zipIdx do
    let [file, model] := line.splitOn "\t" | throw (IO.userError "bad request")
    let g ← graph ("graphs/" ++ file)
    unless g.entry == file do throw (IO.userError s!"wrong export for {file}")
    let start ← IO.monoMsNow
    let result := search g model
    let elapsed := (← IO.monoMsNow) - start
    let id := i + 1
    let tag := s!"ROW {id} {file} {model} {elapsed}ms"
    match result with
    | .error why =>
      IO.println s!"{tag} refused {repr why}"
      if 241 ≤ id && id ≤ 244 then throw (IO.userError s!"missing convergence failure {id}")
    | .ok ⟨_, r⟩ =>
      let s := view r
      let .loop l := s.evidence.witness | throw (IO.userError "expected a loop")
      IO.println s!"{tag} {describe r} stem={l.stem.length} cycle={l.cycle.length}"
      if 241 ≤ id && id ≤ 244 then
        let pos := if id == 241 then 5 else 6
        unless decide (s.evidence.filters = [(("constraints", pos), "constraint")]) &&
            decide (s.evidence.place = ⟨pos + 1, 0⟩) && s.omitted.isEmpty do
          throw (IO.userError s!"wrong filtered failure for {id}")
      else if [239, 240, 245, 246].contains id then
        throw (IO.userError s!"ordinary Spock disagrees at {id}")
    (← IO.getStdout).flush

end F0.V11.Compiled.ConfinedLoop.Search.Controls

open F0.V11.Compiled.ConfinedLoop.Search.Controls in
def main : IO Unit := do
  controls
  corpus
