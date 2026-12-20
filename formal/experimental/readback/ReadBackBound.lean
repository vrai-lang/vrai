import ReadBackAudit
import ReadBackInventoryControls

namespace F0029.RustSearch.ReadBack
open Scope

/-- Specialization removes entry 1. Restore the original provenance
    without touching list identity, ordinal, path, slot, or either span. -/
def restoreOccurrence (o : OccId) : OccId := {o with entry := o.entry + 1}

def restore (b : Binding) : Binding :=
  {b with invariants := b.invariants.map restoreOccurrence
          assumptions := b.assumptions.map restoreOccurrence
          deadlock := match b.deadlock with
            | .absent => .absent
            | .explicit i on lo hi => .explicit (i+1) on lo hi}

structure BoundProjection (p : Packet) (e : Keyed.Evidence p.graph p.id.model)
    (b : Binding) : Prop where
  original : Bound limits p.graph p.call b
  engine : b.mode = .engineLinked
  projected : ∃ d, Bound limits e.normalized p.call d ∧ restore d = b ∧
    ∃ o, d.reads (.predicateFalse 0) = some (.invariant o) ∧
      b.reads (.predicateFalse 0) = some (.invariant (restoreOccurrence o))
  unshiftedRef : ∃ r, e.core.source.frame.header.invs = [r] ∧
    b.invariants = [⟨.invariants,4,0,[r.owner.text,r.member.text],r.span.lo,r.span.hi⟩]

theorem BoundProjection.unique {p e b} (h : BoundProjection p e b) :
    InScope limits p.graph p.call ∧
    (¬ ∃ r, SourceWitnessed limits p.graph p.call r) ∧
    ∀ b', Bound limits p.graph p.call b' → b' = b := by
  have ok := bound_inScope h.original
  exact ⟨ok,(scope_classify ..).1.mp ok,fun _ other => bound_unique other h.original⟩

namespace Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000
set_option pp.maxSteps 35

theorem tailBound : Bound limits tail.graph tail.call TailTranslation.src.1 := by decide +kernel
theorem zeroBound : Bound limits zero.graph zero.call ZeroTranslation.src.1 := by decide +kernel

macro "restoreRequest " p:ident core:ident r:term:max ok:term:max : tactic =>
  `(tactic| (
    let d := (admitted limits ($core).normalized ($p).call).get (by decide +kernel)
    let o := d.invariants.head?.get (by decide +kernel +revert)
    exact ⟨$ok,by kernel_rfl,
      ⟨d,by unfold Bound; kernel_rfl,by kernel_rfl,o,by kernel_rfl,by kernel_rfl⟩,
      ⟨$r,by kernel_rfl,by kernel_rfl⟩⟩))

theorem tailProjection : BoundProjection tail tailCore TailTranslation.inventory.bound := by
  restoreRequest tail tailCore TailTranslation.ref tailBound

theorem zeroProjection : BoundProjection zero zeroCore ZeroTranslation.inventory.bound := by
  restoreRequest zero zeroCore ZeroTranslation.ref zeroBound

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
