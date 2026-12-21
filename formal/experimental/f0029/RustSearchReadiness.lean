import RustSearchQuote

/- #585. The first process evaluates every premise on the exact private input.
   A proposal alone never authorizes a receipt. The kernel process imports
   this module and renders the result from its own theorem's capture. -/
namespace F0029.RustSearch

open Lean (Json toJson)

def response (p : Packet) (r : Result) : Json :=
  let result := match r with
    | .closure n => Json.mkObj [("kind", .str "closure"), ("entries", toJson n)]
    | .deadlock n => Json.mkObj [("kind", .str "deadlock"), ("traceStates", toJson n)]
    | .invariant name i slot n =>
      Json.mkObj [("kind", .str "invariant"), ("name", .str name),
        ("occurrence", toJson i), ("slot", toJson slot), ("traceStates", toJson n)]
  Json.mkObj [("model", .str p.id.model), ("run", .str p.id.run), ("result", result)]

def importGraph (env : Lean.Environment) : Json := Id.run do
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  return toJson rows

set_option Elab.async false
run_cmd do
  IO.FS.writeFile "loaded.json" (importGraph (← Lean.getEnv)).compress
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Json.parse raw >>= decode)
  let r ← IO.ofExcept (inspect p)
  IO.FS.writeFile "order" (if CertifiedRun.continuationFree p.program then "eligible" else "unsupported")
  IO.FS.writeFile "proposal.json" (response p r).compress

end F0029.RustSearch
