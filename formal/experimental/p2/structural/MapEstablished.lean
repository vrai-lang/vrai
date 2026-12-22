import MapPlain
import MapCorrespondence
import MapClosure

namespace F0029.MapRows
open RustSearch Quantified SourceSem
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option pp.maxSteps 180

/-- Private structural endpoint. The named VM observations and the source
    evaluator share one ordered list. This proposition issues no receipt. -/
structure Structural (p : Packet) (r : Result) : Prop where
  observation : Observed p
  answer : p.answer = .closure cover
  count : p.distinct = cover.length
  result : r = .closure cover.length
  distinct : states.Nodup
  complete : states.length = cover.length
  input : p.program = sample.dst
  free : CertifiedRun.continuationFree p.program = true
  aligned : shape p rows = true
  projection : sourceRows p.program cover = some states
  targetsPresent : rows.all (fun x => (sourceRows p.program (targets x)).isSome) = true
  orderedSteps : Ordered p rows
  before : Executed sample.src rows
  after : Executed p.program rows
  sites : sample.calls = sample.kept
  beforeNames : Quantified.names false = rows.map (some ∘ vm)
  afterNames : Quantified.names true = rows.map (some ∘ vm)
  both : ((observed false).zip (observed true)).any (fun (x,y) =>
    x.any fun a => y.any fun b => a.2 > 0 && a.2 == b.2) = true
  safety : Safe p.graph p.id.model
  domain : Domain.FiniteClaim limits p.graph p.id.model p.options
  binding : ∃ b, Scope.Bound limits p.graph p.call b ∧ b.mode = .engineLinked ∧
    Outcome.Agrees p.graph p.id.model b

theorem safetyCheck : checkSafe pkt.graph pkt.id.model states = true := by
  apply structural projected ordered
  · intro ctx starts h
    have eq : (match load pkt.graph pkt.id.model with
      | .ready c _ => c.frame.deadlock.enabled
      | _ => true) = false := by kernel_rfl
    rw [h] at eq
    exact eq
  · kernel_rfl

private theorem bindingOk :
    ∃ b, Scope.Bound limits pkt.graph pkt.call b ∧ b.mode = .engineLinked ∧
      Outcome.agrees pkt.graph pkt.id.model b = true := by
  have pass : (Scope.admitted limits pkt.graph pkt.call).any (fun b =>
      decide (b.mode = .engineLinked) && Outcome.agrees pkt.graph pkt.id.model b) = true :=
    by kernel_rfl
  cases h : Scope.admitted limits pkt.graph pkt.call with
  | none => simp [h] at pass
  | some b => exact ⟨b,h,by simpa [h] using pass⟩

theorem established : Structural pkt proposed.2 := by
  obtain ⟨st,plain⟩ := checked
  obtain ⟨b,bound,engine,agree⟩ := bindingOk
  obtain ⟨domain,slots⟩ := Outcome.source_closure plain bound agree safetyCheck
  exact ⟨by decide +kernel, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by decide +kernel, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    schema, projected, emitted, ordered, original, executed, Quantified.sites,
    source_names, expanded_names, simultaneous, checkSafe_sound safetyCheck,
    domain, b, bound, engine, slots⟩

end F0029.MapRows

namespace F0029.RustSearch
elab "rustCapture%" : term => do Lean.Elab.Term.elabTerm (← `(mapInput%)) none
scoped notation "packetContract%" => MapRows.Structural
namespace Kernel
abbrev proposedPacket := MapRows.proposed
theorem established : MapRows.Structural proposedPacket.1 proposedPacket.2 :=
  MapRows.established
end Kernel
end F0029.RustSearch
