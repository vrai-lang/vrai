import IssuerStatement
import Capture

namespace F0029.RustSearch.Handshake.V1
open B1.V1.Receiver.Terminal.Capture

private def readSubject : IO Subject := do
  let i ← load
  unless i.kept.schema == "vrai.rust-search/1" do
    throw (IO.userError "expected checker-free capture")
  return ⟨i.raw, i.expected, i.packet, i.calls.map fun c => (c.target, c.call, c.receiver)⟩

elab "issuerSubject%" : term => do return Lean.toExpr (← readSubject)

def initial : Subject := issuerSubject%

end F0029.RustSearch.Handshake.V1
