import RustSearchQuote

/- #585. The first process evaluates every premise on the exact private input.
   A proposal alone never authorizes a receipt. The kernel process imports
   this module and renders the result from its own theorem's capture. -/
namespace F0029.RustSearch

open Lean (Json)

set_option Elab.async false
run_cmd do
  IO.FS.writeFile "loaded.json" (importGraph (← Lean.getEnv)).compress
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Json.parse raw >>= decode)
  let r ← IO.ofExcept (inspect p)
  IO.FS.writeFile "order" (if CertifiedRun.continuationFree p.program then "eligible" else "unsupported")
  IO.FS.writeFile "proposal.json" (response p r).compress

end F0029.RustSearch
