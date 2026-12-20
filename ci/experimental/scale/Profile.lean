import RustSearchQuote

/- Diagnostic timings only. Do not use the result of this command as a proof. -/
namespace F0029.RustSearch.Scale
open Pipeline

private def measure {α : Type} (label : String) (work : Unit → α) : IO α := do
  let start ← IO.monoNanosNow
  let result := work ()
  let stop ← IO.monoNanosNow
  IO.FS.withFile "profile-phases" .append fun h => do
    h.putStrLn s!"{label} {stop - start}"
  return result

def profile : IO Unit := do
  let text ← IO.FS.readFile "rust-run.json"
  let raw ← IO.ofExcept (← measure "json" fun _ => Lean.Json.parse text)
  let p ← IO.ofExcept (← measure "decode" fun _ => decode raw)
  unless CertifiedRun.continuationFree p.program do throw <| IO.userError "ineligible"
  let .closure xs := p.answer | throw <| IO.userError "not a closure"
  let .ok c := SpockIR.Ctx.load p.program | throw <| IO.userError "load"
  let unique ← measure "shape" fun _ => decide (xs.Nodup ∧ xs.length = p.distinct)
  let initial ← measure "initial" fun _ => CertifiedRun.initial c
  let rows ← measure "local" fun _ => xs.all (CertifiedRun.row c)
  let closed ← measure "closure" fun _ => Certificate273.closure c xs
  unless unique && initial && rows && closed do throw <| IO.userError "IR diagnostic failed"
  let some ss ← measure "map" (fun _ => sourceRows p.program xs) | throw <| IO.userError "map"
  let safe ← measure "source" fun _ => SourceSem.checkSafe p.graph p.id.model ss
  let ready ← measure "prepare" fun _ => prepare p
  match ready with
  | .error reason => IO.println s!"UNSUPPORTED {reason}"
  | .ok a =>
    let tree ← measure "tree" fun _ => Tree.ofList (ordered (coreRows p.program xs))
    let core ← measure "core" fun _ => Finite.accepts a.core (.closure tree)
    IO.println s!"PROFILE {xs.length} ir=true source={safe} core={core}"

run_cmd do profile
end F0029.RustSearch.Scale
