import ReadBackAudit
import ReadBackBound
import ReadBackInventoryControls

namespace F0029.RustSearch.ReadBack
open Scope
namespace Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000
set_option pp.maxSteps 35

/-- These inputs must still be refused by the classifier on the raw
    syntax. A failed core translation or failed admission cannot substitute. -/
def missing (p : Packet) (owner : String) : _root_.Surface.Graph :=
  change p.graph fun
    | .impl i => if i.ty.text == owner then .impl {i with items := i.items.dropLast} else .impl i
    | item => item

theorem scopeControls :
    [ambiguous,missing tail "Tail",missing tail "Mem",(rebind tail "Mem").graph].all
      (fun g => (admitted limits g tail.call).isNone) = true ∧
    (admitted limits tail.graph ⟨tail.id.model,[("experimental-certify","finite")]⟩).isNone = true ∧
    (admitted ⟨1⟩ tail.graph tail.call).isNone = true ∧
    ¬ Bound limits tail.graph tail.call ZeroTranslation.src.1 ∧
    ¬ Bound limits zero.graph zero.call TailTranslation.src.1 := by decide +kernel

theorem plainAdmitted :
    [retained% "one_proc",retained% "two_procs",retained% "three_rms"].all
      (fun p => (admitted limits p.graph p.call).isSome) = true := by decide +kernel

run_cmd do
  audit [``Scope.scope_classify, ``Scope.covered, ``Scope.covered_entries, ``Scope.covered_items,
    ``Scope.covered_members, ``Scope.bound_unique, ``BoundProjection.unique,
    ``tailBound, ``zeroBound, ``tailProjection, ``zeroProjection, ``scopeControls, ``plainAdmitted]
  IO.println "PASS keyed source scope and request transport only, no issuance"

end Tests
end F0029.RustSearch.ReadBack
