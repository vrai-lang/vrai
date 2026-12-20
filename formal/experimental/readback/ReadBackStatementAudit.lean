import ReadBackExpected
import ReadBackIntake

namespace F0029.RustSearch.ReadBack
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_cmd do
  intake
    [(``Tests.tailVerified, ``ReadBackExpected.safePacket),
     (``Tests.zeroVerified, ``ReadBackExpected.replayPacket)]
    (``Tests.zeroVerified, ``ReadBackExpected.wrongSlot)

end F0029.RustSearch.ReadBack
