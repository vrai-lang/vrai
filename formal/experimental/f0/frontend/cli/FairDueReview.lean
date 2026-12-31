import FairDueSeal
import FairDeadlineQuote
import CanonicalQuote

/-! Only literal data enters the theorem. No search or engine decoder import. -/
namespace DueJob
open Lean F0.V11 FairDeadlineStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

deriving instance ToExpr for Ordinary
deriving instance ToExpr for Selection
deriving instance ToExpr for FairDueSeal.Candidate

def selectionOf (j : Json) (tr : List V) : Except String Selection := do
  let m ← j.getObjValAs? String "model"
  let cap ← j.getObjValAs? Nat "cap"
  let work ← j.getObjValAs? Nat "work"
  let status ← j.getObjValAs? Nat "exit"
  match status, tr with
  | 0, [] => return ⟨m, cap, work, .holds⟩
  | 1, _ :: _ =>
    let place : Occurrence := ⟨← j.getObjValAs? Nat "position", ← j.getObjValAs? Nat "index"⟩
    return ⟨m, cap, work, .refuted place tr (← j.getObjValAs? Nat "t") (← j.getObjValAs? Nat "far")⟩
  | _, _ => throw "wrong ordinary outcome"

def literalSelection : IO Selection := do
  let j ← fileJson "selection.json"
  match valuesOf (← fileJson "history.json") >>= selectionOf j with
  | .ok s => return s
  | .error e => throw (.userError e)

def candidateOf (s : Selection) (j : Json) : Except String FairDueSeal.Candidate := do
  let vs ← valuesOf (← j.getObjVal? "states")
  let states := ("states", toJson (vs.map V.toJson))
  let all := F0.V11.build vs
  match s.ordinary with
  | .holds =>
    let ways ← F0.V11.Map.ofJson Way.ofJson (← j.getObjVal? "ways")
    let .due d ← Kept.ofJson (← j.getObjVal? "ranks") | throw "expected deadline ranks"
    let fields := [states, ("ways", ways.toJson Way.toJson), ("ranks", (Kept.due d).toJson)]
    unless (Json.mkObj fields).compress == j.compress do throw "invalid positive data"
    return .positive all ways d
  | .refuted _ tr t far =>
    let l ← Loop.ofJson (← j.getObjVal? "loop")
    unless (Json.mkObj [states, ("loop", l.toJson)]).compress == j.compress do
      throw "invalid negative data"
    return .negative all tr l ⟨t, far⟩

elab "dueSelection%" : term => return toExpr (← literalSelection)
elab "dueCandidate%" : term => do
  match candidateOf (← literalSelection) (← fileJson "due.json") with
  | .ok c => return toExpr c
  | .error e => throwError "{e}"

def subject : Surface.Graph := inputGraph% "graph.json"
def choice : Selection := dueSelection%
def evidence : FairDueSeal.Candidate := dueCandidate%

theorem supported : (readDeadline subject choice.model).isSome = true := kernel_rfl%
def reading : FairDeadlineStatementV11.Reading := (readDeadline subject choice.model).get supported

theorem accepted : FairDueSeal.check subject choice evidence =
    .accepted (reading.bind subject choice) evidence.outcome := kernel_rfl%

theorem verified : Claim subject choice (reading.bind subject choice) evidence.outcome :=
  FairDueSeal.check_sound accepted

end DueJob
