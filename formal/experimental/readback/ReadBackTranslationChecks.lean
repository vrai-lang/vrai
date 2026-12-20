import ReadBackTranslationControls
import ReadBackAudit

namespace F0029.RustSearch.ReadBack.Tests

run_cmd do
  audit [``TailTranslation.front, ``TailTranslation.full, ``TailTranslation.discipline,
    ``TailTranslation.accepted, ``TailTranslation.same,
    ``ZeroTranslation.front, ``ZeroTranslation.full, ``ZeroTranslation.discipline,
    ``ZeroTranslation.accepted, ``ZeroTranslation.same,
    ``tailTranslated, ``zeroTranslated, ``Translated.fromIR,
    ``separates, ``alteredTail, ``alteredZero, ``crossedTranslations]
  IO.println "PASS read-back translation and lowering only, no issuance"

end F0029.RustSearch.ReadBack.Tests
