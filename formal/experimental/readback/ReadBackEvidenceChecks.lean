import ReadBackInventoryControls
import ReadBackAudit

namespace F0029.RustSearch.ReadBack.Tests

run_cmd do
  audit [``Keyed.Evidence.complete, ``produced, ``tailProduced, ``zeroProduced,
    ``firstEdge, ``declarations, ``SourceSem.Outcome.agrees_sound,
    ``TailTranslation.published, ``TailTranslation.written, ``TailTranslation.alignment,
    ``TailTranslation.inventory, ``TailTranslation.attached,
    ``ZeroTranslation.published, ``ZeroTranslation.written, ``ZeroTranslation.alignment,
    ``ZeroTranslation.inventory, ``ZeroTranslation.attached,
    ``originalOccurrences, ``tailSubstitutions, ``zeroSubstitutions, ``completeCatalog, ``changedHandler]
  IO.println "PASS keyed evidence and original inventory only, no issuance"

end F0029.RustSearch.ReadBack.Tests
