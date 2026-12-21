import B1V1Fixtures

/- Test projection for the shared /3 matrix. This reads only the original
   source export, strict test invocation and independent Rust lowering.
   The preflight has no search result, provider selection input or packet. -/
namespace B1.V1.Scheduled.Sample
open Lean (Json toJson)
open F0029.RustSearch

private def preflight (dir : String) : IO Unit := do
  let root := s!"captures/{dir}"
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{root}/graph.json"))
  let g ← IO.ofExcept (Surface.decodeGraph raw)
  let [m] := g.models | throw (IO.userError "expected one model")
  let c : Scope.Invocation :=
    ⟨m,[("experimental-certified-run",""),("experimental-require-certification",""),
        ("model",m),("root",".")]⟩
  let some a := admit g c | throw (IO.userError s!"{dir}: B1 refusal")
  let independent ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{root}/validated.json"))
  let [row] ← IO.ofExcept (independent.getObjValAs? (List Json) "rows")
    | throw (IO.userError "expected one lowering")
  let ir ← IO.ofExcept (Json.parse (← IO.ofExcept (row.getObjValAs? String "ir")))
  let p ← IO.ofExcept (SpockIR.decodeProgram ir)
  unless strict m c.options && p.model.name == m && supportedModel p.model &&
      stateLayout a.header p && CertifiedRun.continuationFree p do
    throw (IO.userError "wrong model, policy, layout or #608 refusal")
  let l := a.layout
  let bounds := l.binding.generated.map (·.name)
  -- Request.json consumes just the entry and model. Digest fields are
  -- deliberately unavailable at this projection.
  let ref : CertifiedRun.Identity := ⟨g.entry,m,"","","","","",""⟩
  let requests := (requested l).map (Request.json ref)
  let data := Json.mkObj [("graph",raw),("program",ir),("options",toJson c.options),
    ("requests",toJson requests),("bounds",toJson bounds),("delta",toJson l.delta),
    ("slots",toJson (l.sites.map (·.physical))),("enabled",toJson l.binding.deadlock.enabled),
    ("continuationFree",toJson (CertifiedRun.continuationFree p))]
  IO.FS.writeFile s!"{root}/layout.json" data.compress
  IO.println s!"{m} bounds={bounds} delta={l.delta} slots={l.sites.map (·.physical)}"

-- Reuse the two existing violation observations without another search.
-- Their indices come from the typed component, never a name-based guess.
private def priorReport (dir : String) : IO Unit := do
  let x ← IO.ofExcept (fixture (← readObservation dir))
  let w ← IO.ofExcept (propose x.expected x.retained x.packet x.layout)
  let t := w.result
  let reply := response w.packet (.invariant t.name t.occurrence t.slot t.traceStates)
  IO.FS.writeFile s!"captures/{dir}/diagnosis.json"
    (← IO.ofExcept (reply.getObjVal? "result")).compress

#eval do
  for dir in ["orbit","die_hard","front"] do preflight dir
  for dir in ["die_hard","front"] do priorReport dir

end B1.V1.Scheduled.Sample
