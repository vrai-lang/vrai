import B1V1Inventory
import B1RowScheduled
import B1SafeCover
import B0V1Source

namespace B1.V1.Scheduled
open F0029 RustSearch B1Feas

variable {p : Packet} {a : Admission p.graph p.call} {ir : SpockIR.Ctx}

private theorem sameLength {prog xs cs ss} (ok : SameRows prog xs cs ss) :
    ss.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

private theorem evidenceAgreement (a : Admission p.graph p.call) :
    SourceSem.Outcome.agrees p.graph p.call.model a.layout.binding = true := by
  have aligned := a.agreement.semantic
  unfold SourceSem.Outcome.Agrees at aligned
  unfold SourceSem.Outcome.agrees
  split at aligned
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true aligned.1,decide_eq_true aligned.2⟩
  · contradiction

-- A single typed answer supplies all four representations. The source
-- projection stays with RustSearch.sourceRows, including repeated states.
structure AnswerProof (p : Packet) (a : Admission p.graph p.call) (ir : SpockIR.Ctx)
    (t : NamedReport) (xs : List SpockIR.Val) (ss : List SourceSem.Val) : Prop where
  request : p.requests[t.occurrence]?.map Request.name = some t.name
  count : t.traceStates = xs.length
  typed : xs ≠ [] ∧ xs.all (Pipeline.Lowering.vtB p.program
    (Pipeline.Lowering.stateTy p.program)) = true
  needed : Required a ir xs t.occurrence
  aligned : RowAdapter.aligned a.header ir.prog xs = true
  linked : ∃ r : Site, ∃ x y, r.physical = t.slot ∧ RowAdapter.Linked a ir xs t.occurrence r x y ss
  irReplay : Replay ir t.occurrence xs ∧ ¬ Pipeline.Lowering.IRSafe ir
  translated : NamedFailure a.core.model (traceOf p xs) t.slot
  certified : ∃ x y, t.name = x ++ "::" ++ y ∧ Finite.Certified a.core
    (.failure (.invariant t.occurrence t.slot x y) (traceOf p xs))
  same : SameRows p.program xs (coreRows p.program xs) ss
  mapped : sourceRows p.program xs = some ss
  publicData : Ordinary p.graph p.call → Certifies contract p.graph p.call a.layout (.invariant t) ss

theorem attach {i slot xs site name}
    (load : SpockIR.Ctx.load p.program = .ok ir)
    (hit : a.layout.sites[i]? = some site)
    (address : slot = site.physical ∧ name = String.intercalate "::" site.written.key ∧
      p.requests[i]?.map Request.name = some name)
    (typed : xs ≠ [] ∧ List.all xs (Pipeline.Lowering.vtB p.program
      (Pipeline.Lowering.stateTy p.program)) = true)
    (names : SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true)
    (aligned : RowAdapter.aligned a.header ir.prog xs = true)
    (pass : check a ir xs i = true) :
    ∃ ss, AnswerProof p a ir ⟨name,i,slot,xs.length⟩ xs ss := by
  have ok := required pass
  obtain ⟨r,x,y,ss,h⟩ := ok.rows
  cases Option.some.inj (hit.symm.trans h.site)
  obtain ⟨rfl,rfl,req⟩ := address
  have prog := Rows.loadedProgram load
  have trace : Named.trace ir xs = traceOf p xs := by rw [Named.trace,prog]; rfl
  have link := RowAdapter.bridge aligned h
  have data := link.projection.read
  rw [prog] at data
  have same := link.projection.positions
  rw [prog] at same
  obtain ⟨_,raw,refuted,translated⟩ := Rows.named ok.compared h.raw h.translated
  have cert := Finite.certify a.core _ a.ready h.finite
  rw [trace] at cert
  change NamedFailure _ (Named.trace ir xs) _ at translated
  rw [trace] at translated
  refine ⟨ss,req,rfl,typed,ok,aligned,⟨site,x,y,rfl,link⟩,⟨raw,refuted⟩,translated,⟨x,y,?_,cert⟩,same,data,?_⟩
  · change String.intercalate "::" site.written.key = _
    rw [h.key]
    rfl
  intro plain
  have replay := link.exactRows.path
  refine ⟨rfl,plain,a.bound,a.bound.identity.2.2.1,a.crossed,a.agreement,ok.semantic,?_⟩
  refine ⟨⟨site,hit,h.atSite,rfl,rfl,?_⟩,h.atSite.2.2.1,names,sameLength same,link.agree,
    replay,link.engine,SourceSem.replay_violation replay,B0.V1.unsafe_of_replay replay⟩
  exact Bool.and_eq_true_iff.mpr ⟨evidenceAgreement a,h.source⟩

-- Only the finite search index is ordered. Source rows and the reported
-- count are projections of the original capture.
theorem coverSource {xs n} (proof : Cover.Evidence a p.program ir xs n)
    (plain : Ordinary p.graph p.call) :
    ∃ ss, sourceRows p.program xs = some ss ∧
      Certifies contract p.graph p.call a.layout (.closure n) ss := by
  obtain ⟨ss,rows,count,checked,ctx,starts,loaded,closed⟩ := proof.source
  refine ⟨ss,rows.read,rfl,plain,a.bound,a.bound.identity.2.2.1,a.crossed,a.agreement,
    a.agreement.semantic,?_⟩
  refine ⟨count,?_,Bool.and_eq_true_iff.mpr ⟨evidenceAgreement a,checked⟩,
    ⟨ctx,starts,loaded,closed,fun _ => SourceSem.reachable_mem closed.starts closed.closed⟩,
    proof.safe⟩
  intro empty
  exact proof.entries.1 (List.length_eq_zero_iff.mp
    (proof.entries.2.2.trans (count.symm.trans (by rw [empty]; rfl))))

end B1.V1.Scheduled
