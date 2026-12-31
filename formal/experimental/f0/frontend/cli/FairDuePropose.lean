import FairDueBuild
import FairDeadlineQuote
import V11Witness

/-! Untrusted data only. The release step decodes the original states again. -/
namespace DueSearch
open Lean F0.V11 FairDeadlineStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def ordered : Tree → List V
  | .leaf => []
  | .node a v b => ordered a ++ (v :: ordered b)

def readChoice (j : Json) (history : List V) : Except String Selection := do
  let ordinary ← if history.isEmpty then pure Ordinary.holds else do
    let pos ← j.getObjValAs? Nat "position"
    let idx ← j.getObjValAs? Nat "index"
    pure (Ordinary.refuted ⟨pos, idx⟩ history (← j.getObjValAs? Nat "t") (← j.getObjValAs? Nat "far"))
  return ⟨← j.getObjValAs? String "model", ← j.getObjValAs? Nat "cap",
    ← j.getObjValAs? Nat "work", ordinary⟩

run_cmd do
  let g ← graphFile "graph.json"
  let j ← fileJson "selection.json"
  let .ok m := j.getObjValAs? String "model" | throwError "missing model"
  let .ok limit := j.getObjValAs? Nat "limit" | throwError "missing state limit"
  let tr := (← engineTrace g m "selection.json").reverse
  let .ok s := readChoice j tr | throwError "missing ordinary selection"
  -- Keep the decoder out of the proof module. These literals are untrusted
  -- until Confirm restates the theorem at its own independent selection.
  IO.FS.writeFile "history.json" (toJson (tr.map V.toJson)).compress
  let some data := FairDueBuild.propose g s limit | throwError "no deadline proposal"
  let states := fun all => ("states", toJson ((ordered all).map V.toJson))
  let fields : List (String × Json) ← match s.ordinary, data with
    | .holds, .inl (all, ways, ranks) =>
      pure [states all, ("ways", ways.toJson Way.toJson), ("ranks", (Kept.due ranks).toJson)]
    | .refuted .., .inr (all, l) => pure [states all, ("loop", l.toJson)]
    | _, _ => throwError "opposite deadline proposal"
  IO.FS.writeFile "due.json" (Json.mkObj fields).compress

end DueSearch
