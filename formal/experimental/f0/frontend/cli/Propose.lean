import Pilot
import BoundSearch

open Pilot F0.Canonical Frontend SourceDraft in
run_cmd do
  let g ← BoundFinite.input
  let m ← readModel
  let .ok c := read g m | do
    IO.FS.writeFile "refusal" "unsupported source"
    throwError "canonical refusal"
  IO.FS.writeFile "scope.json" (report c).compress
  if !(omitted c.plan).isEmpty && (← IO.FS.readFile "consent") != "yes" then
    IO.FS.writeFile "refusal" "projection consent required"
    throwError "projection consent required"
  let mut w : Option Finite.Witness := none
  if strategy c == "finite" then
    let some fuel := (← IO.FS.readFile "limit").toNat? | throwError "missing budget"
    match BoundFinite.propose g m fuel with
    | .error msg =>
      IO.FS.writeFile "refusal" msg
      throwError "no finite candidate"
    | .ok candidate => w := some candidate
  IO.FS.writeFile "packet.json" (packet c w).compress
  IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
