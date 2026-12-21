import RustSearchQuote

/- Reuse B3's typed packet decoder and the #608 check. Quotation stays
   inside each fresh verification process. No precomputed states. -/
namespace F0029.RustSearch.Scale
def readIR : IO (SpockIR.Program × List SpockIR.Val) := do
  let text ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse text >>= decode)
  let .closure xs := p.answer | throw <| IO.userError "expected a closure"
  unless CertifiedRun.continuationFree p.program do throw <| IO.userError "ineligible"
  return (p.program, xs)

elab "scaleIR%" : term => do
  return Lean.toExpr (← readIR)

end F0029.RustSearch.Scale
