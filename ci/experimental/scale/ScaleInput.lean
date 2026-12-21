import RustSearchQuote
import ExactDecode

/- Reuse B3's typed packet decoder and the #608 check. Quotation stays
   inside each fresh verification process. No precomputed states. -/
namespace F0029.RustSearch.Scale
def readClosure (fast : Bool) : IO (Packet × List SpockIR.Val) := do
  let text ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse text >>= (if fast then specialized.val else decode))
  let .closure xs := p.answer | throw <| IO.userError "expected a closure"
  unless CertifiedRun.continuationFree p.program do throw <| IO.userError "ineligible"
  return (p, xs)

def readIR (fast : Bool) : IO (SpockIR.Program × List SpockIR.Val) := do
  let (p, xs) ← readClosure fast
  return (p.program, xs)

elab "scaleIR%" : term => do
  return Lean.toExpr (← readIR false)

end F0029.RustSearch.Scale
