import B0V1Packet
import B0V1Route

/- Diagnostic only. This file is never imported by a proof. Each label
   starts before the operation, so a deadline leaves a useful last marker. -/
namespace F0029.RustSearch.Scale
open Pipeline

private def mark (label : String) : IO Unit :=
  IO.FS.withFile "selector-phases" .append fun f => do
    f.putStrLn s!"{label} {← IO.monoNanosNow}"

def profile : IO Unit := do
  let text ← IO.FS.readFile "rust-run.json"
  mark "parse"
  let raw ← IO.ofExcept (Lean.Json.parse text)
  mark "decode"
  let p ← IO.ofExcept (decode raw)
  mark "order"
  unless CertifiedRun.continuationFree p.program do throw <| IO.userError "ineligible"
  let .closure xs := p.answer | throw <| IO.userError "not a closure"
  mark "route"
  let .source ← IO.ofExcept (B0.V1.route p.graph p.id.model)
    | throw <| IO.userError "outside B0"
  mark "observation"
  let obs ← IO.ofExcept (requireFact "incorrect observation" (Observed p))
  mark "classify"
  let .ok q := B0.classify B0.installed p.graph p.id.model
    | throw <| IO.userError "classification"
  mark "aligned"
  unless B0.V1.aligned p q do throw <| IO.userError "alignment"
  mark "admit"
  let b ← IO.ofExcept (admitEngine p)
  mark "produce"
  let some c := Machine.produce p.graph p.id.model | throw <| IO.userError "produce"
  mark "loadInputs"
  let a ← IO.ofExcept (loadInputs p c.model obs.down b.val b.property)
  mark "distinct"
  unless decide xs.Nodup do throw <| IO.userError "duplicates"
  mark "IR"
  let _ ← IO.ofExcept (CertifiedRun.cover a.ir xs)
  mark "sourceRows"
  let some ss := sourceRows p.program xs | throw <| IO.userError "map"
  mark "coreRows"
  let data := ordered (coreRows p.program xs)
  let tree := Tree.ofList data
  unless decide (tree.toList = data) do throw <| IO.userError "index"
  mark "core"
  unless Finite.accepts a.core (.closure tree) do throw <| IO.userError "core"
  mark "checkSafe"
  unless SourceSem.checkSafe p.graph p.id.model ss do throw <| IO.userError "source"
  mark "project"
  let result := Result.closure xs.length
  let some s := B0.V1.project p a.binding result | throw <| IO.userError "project"
  mark "sourceOK"
  unless B0.V1.sourceOK p.graph p.call q (B0.V1.sites p) (B0.V1.summary result) s do
    throw <| IO.userError "source receipt"
  mark "end"

run_cmd do profile
end F0029.RustSearch.Scale
