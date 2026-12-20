import ReadBackReading
import ReadBackAudit

namespace F0029.RustSearch.ReadBack

run_cmd do
  audit [``Linked.selection, ``Linked.agrees, ``Translated.fromIR, ``Substitution.safe,
    ``KeyedReceipt.both, ``KeyedReceipt.engine, ``KeyedReceipt.accepted, ``KeyedReceipt.result_eq,
    ``KeyedReceipt.disjoint, ``Verified.receipt, ``verified_plain, ``verified_restrictions,
    ``verified_keyed, ``RoutedReceipt.engine, ``RoutedReceipt.accepted, ``RoutedReceipt.result_eq,
    ``RoutedReceipt.source, ``RoutedReceipt.production, ``ReceiptFor.production]
  IO.println "PASS keyed contract and unchanged plain endpoints, no issuance"

end F0029.RustSearch.ReadBack
