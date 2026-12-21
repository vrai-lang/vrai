import B1V1Wrapper

/- Private typed gate only. Both reads are data, with identity fixed by
   the parent. This statement makes no assertion about byte custody. -/
namespace B1.V1.Scheduled
open F0029.RustSearch

structure Verified (expected : CertifiedRun.Identity) (first second : WireRead) : Prop where
  same : second = first
  schema : second.schema = "vrai.rust-search/3"
  issuer : second.issuer = contract
  identity : second.packet.id = expected ∧ second.packet.id = second.packet.observed.id
  status : AnswerStatus second.packet
  evidence : ∃ l, layoutOf second.packet = some l ∧
    Paired expected l first.toWrapper second.toWrapper ∧
    Checked expected second.toRetained second.packet l second.result ∧
    ∃ xs ss, rowsAt second.packet xs second.result ∧
      sourceRows second.packet.program xs = some ss ∧
      Certifies second.issuer second.packet.graph second.packet.call l second.result ss

theorem Kernel.establish {expected : CertifiedRun.Identity} {first second : WireRead}
    (confirmed : first.confirmed expected = true)
    (same : second = first)
    (plain : Ordinary second.packet.graph second.packet.call) :
    Verified expected first second := by
  rw [Wrapper.confirmed, Option.any_eq_true] at confirmed
  obtain ⟨l,layout,ok⟩ := confirmed
  have pair : Paired expected l first.toWrapper second.toWrapper :=
    ⟨congrArg WireRead.toWrapper same,ok⟩
  have checked := pair.checked plain
  obtain ⟨schema,tag,parent,engine,status⟩ := checked.toComponents.identity
  exact ⟨same,schema,tag,⟨parent,engine⟩,status,l,by rw [same]; exact layout,pair,checked,checked.source⟩

-- The same report selects the source verdict. Closure means containment,
-- with no converse reachability or search-order claim.
theorem Verified.verdict {expected first second} (ok : Verified expected first second) :
    match (generalizing := false) second.result with
    | .closure n => SourceSem.Safe second.packet.graph second.packet.call.model ∧
        n = second.packet.distinct ∧
        ∃ ctx starts ss, SourceSem.load second.packet.graph second.packet.call.model =
          .ready ctx starts ∧ ss.length = n ∧ SourceSem.Closure ctx starts ss ∧
          ∀ v, SourceSem.Reachable ctx starts v → v ∈ ss
    | .invariant t => ¬ SourceSem.Safe second.packet.graph second.packet.call.model ∧
        ∃ tr, tr.length = t.traceStates ∧ SourceSem.Replay second.packet.graph
          second.packet.call.model tr (.predicateFalse t.slot) ∧
          SourceSem.EngineNames second.packet.graph second.packet.call.model tr (.predicateFalse t.slot) := by
  obtain ⟨_,_,_,_,_,ss,atRows,_,cert⟩ := ok.evidence
  have claim := cert.verdict
  generalize second.result = t at atRows claim ⊢
  cases t with
  | closure n =>
    obtain ⟨ctx,starts,loaded,closed,all⟩ := claim.closed
    exact ⟨claim.safe,atRows.2,ctx,starts,ss,loaded,claim.count,closed,all⟩
  | invariant t => exact ⟨claim.refutes,ss,claim.count,claim.replay,claim.engineNames⟩

#print axioms Kernel.establish
#print axioms Verified.verdict
end B1.V1.Scheduled
