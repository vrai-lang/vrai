import ReadBackOutcomes
import ReadBackReferences

namespace ReadBackExpected
open F0029.RustSearch F0029.RustSearch.ReadBack
open F0029.RustSearch.ReadBack.Tests

def safePacket : Prop := Verified tailWire.1 (some tailWire.2) (.closure 13)

def replayPacket : Prop :=
  Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 0 2)

def wrongSlot : Prop :=
  Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 1 2)

end ReadBackExpected
