import MapRows

namespace F0029.MapRows
open RustSearch

def readPacket : IO Packet := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "rust-run.json") >>= decode)

/-- Only a proposed closure. No receipt or provider dispatch. -/
elab "mapInput%" : term => quoteCapture fun p => do
  let .closure xs := p.answer | throw "expected a closure packet"
  return .closure xs.length

def proposed : Packet × Result := mapInput%
abbrev pkt := proposed.1

end F0029.MapRows
