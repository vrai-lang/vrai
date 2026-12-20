import RustSearchQuote

/- Give only the prefix to the semantic check. Neither the original count
   check nor Rust's earlier custody rejection can reject it here. -/
namespace F0029.RustSearch.Scale
run_cmd do
  let text ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse text >>= decode)
  let .closure xs := p.answer | throwError "expected closure"
  let .ok c := SpockIR.Ctx.load p.program | throwError "could not load IR"
  let ys := xs.dropLast
  unless ys.length + 1 == p.distinct && !ys.isEmpty do throwError "wrong mutation"
  match CertifiedRun.cover c ys with
  | .error "cover not closed" => IO.println "rejected missing reachable successor"
  | .error e => throwError "wrong refusal {e}"
  | .ok _ => throwError "admitted a missing successor"
end F0029.RustSearch.Scale
