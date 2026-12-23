import MapEstablished

namespace F0029.RustSearch
open TCommit.V1
scoped notation "rustCapture%" => TCommit.V1.Subject.proposal tcommitSubject%
scoped notation "packetContract%" =>
  TCommit.V1.Certifies TCommit.V1.contract TCommit.V1.initial tcommitSubject%

namespace Kernel
open SourceSem
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option pp.maxSteps 120

def proposedPacket := initial.proposal

/-- Retain the zero-based helper index, key, arm ordinal and successor.
    Reject unknown sites instead of assigning them to the second helper. -/
private def number (r : Quantified.Row) : Option Row := do
  let es ← r.2.mapM fun (site,k,j,v) => do
    let some i := Quantified.sample.calls.findIdx? (· == site) | none
    return (i,j,k,v)
  return (r.1,es)

private theorem correspondence : Quantified.sample.rows.mapM number = some initial.rows :=
  by kernel_rfl

private theorem sameCover : initial.rows.map Prod.fst = MapRows.cover := by
  have h := congrArg (Option.map (List.map Prod.fst)) correspondence
  exact Option.some.inj (h.symm.trans (by kernel_rfl))

private theorem pair : ∃ r ∈ initial.rows, pairs r.2 := by
  have atRow : 19 < initial.rows.length := by decide +kernel
  exact ⟨_,List.getElem_mem atRow,by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem established : Certifies contract initial initial proposedPacket.1 proposedPacket.2 := by
  have evidence := MapRows.established
  refine ⟨⟨rfl,by kernel_rfl⟩,rfl,rfl,⟨by kernel_rfl,by kernel_rfl⟩,
    ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,
    by kernel_rfl,by kernel_rfl,⟨rfl,rfl,rfl⟩,by kernel_rfl,evidence.free,
    evidence.answer.trans (congrArg Answer.closure sameCover.symm),
    ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,
    pair,⟨⟨initial.packet.program,#[]⟩,by kernel_rfl,by kernel_rfl⟩,?_,evidence.safety⟩
  have safe := MapRows.safetyCheck
  unfold checkSafe at safe
  have steps : match load MapRows.pkt.graph MapRows.pkt.id.model with
    | .ready ctx _ =>
      ctx.frame.deadlock.enabled = false ∧
      MapRows.states.map (step ctx) = initial.rows.map (fun r =>
        Run.done ((sourceRows MapRows.pkt.program (outputs r)).getD []) false)
    | _ => False := by exact ⟨by kernel_rfl,by kernel_rfl⟩
  split at safe
  · rename_i ctx starts loaded
    rw [loaded] at steps
    exact ⟨ctx,starts,MapRows.states,loaded,steps.1,by kernel_rfl,evidence.distinct,
      by kernel_rfl,closedSafe_closure safe,steps.2,by kernel_rfl⟩
  · contradiction

end Kernel
end F0029.RustSearch
