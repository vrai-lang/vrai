import RustSearchQuote

/- Reuse B3's typed packet decoder and the #608 check. Quotation stays
   inside each fresh verification process. No precomputed states. -/
namespace F0029.RustSearch.Scale
elab "scaleIR%" : term => do
  let text ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse text >>= decode)
  let .closure xs := p.answer | throwError "expected a closure"
  unless CertifiedRun.continuationFree p.program do throwError "ineligible"
  return Lean.toExpr (p.program, xs)

end F0029.RustSearch.Scale
