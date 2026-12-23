import MapRows
import TCommitData

namespace F0029.MapRows
open RustSearch
def readPacket : IO Packet := do return (← TCommit.V1.readSubject).packet
def proposed := TCommit.V1.initial.proposal
abbrev pkt := proposed.1
end F0029.MapRows
