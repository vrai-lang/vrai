import B1V1Inventory
import B1V1Named
import B0V1Source

namespace B1.V1.Scheduled
open F0029 RustSearch B1Feas

variable {p : Packet} {a : Admission p.graph p.call} {ir : SpockIR.Ctx}

private theorem sameLength {prog xs cs ss} (ok : SameRows prog xs cs ss) :
    ss.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

-- A single typed answer supplies all four representations. The source
-- projection stays with RustSearch.sourceRows, including repeated states.
structure AnswerProof (p : Packet) (a : Admission p.graph p.call) (ir : SpockIR.Ctx)
    (t : Report) (xs : List SpockIR.Val) (ss : List SourceSem.Val) : Prop where
  request : p.requests[t.occurrence]?.map Request.name = some t.name
  count : t.traceStates = xs.length
  typed : xs ≠ [] ∧ xs.all (Pipeline.Lowering.vtB p.program
    (Pipeline.Lowering.stateTy p.program)) = true
  needed : Required a ir xs t.occurrence
  irReplay : Replay ir t.occurrence xs ∧ ¬ Pipeline.Lowering.IRSafe ir
  translated : NamedFailure a.core.model (traceOf p xs) t.slot
  certified : ∃ x y, t.name = x ++ "::" ++ y ∧ Finite.Certified a.core
    (.failure (.invariant t.occurrence t.slot x y) (traceOf p xs))
  same : SameRows p.program xs (coreRows p.program xs) ss
  mapped : sourceRows p.program xs = some ss
  publicData : Ordinary p.graph p.call → Certifies contract p.graph p.call a.layout t ss

theorem attach {i slot xs site name}
    (load : SpockIR.Ctx.load p.program = .ok ir)
    (hit : a.layout.sites[i]? = some site)
    (address : slot = site.physical ∧ name = String.intercalate "::" site.written.key ∧
      p.requests[i]?.map Request.name = some name)
    (typed : xs ≠ [] ∧ List.all xs (Pipeline.Lowering.vtB p.program
      (Pipeline.Lowering.stateTy p.program)) = true)
    (names : SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true)
    (pass : check a ir xs i = true) :
    ∃ ss, AnswerProof p a ir ⟨name,i,slot,xs.length⟩ xs ss := by
  have ok := required pass
  obtain ⟨r,x,y,ss,h⟩ := ok.rows
  cases Option.some.inj (hit.symm.trans h.site)
  obtain ⟨rfl,rfl,req⟩ := address
  have prog := Rows.loadedProgram load
  have trace : Named.trace ir xs = traceOf p xs := by rw [Named.trace,prog]; rfl
  have data := h.mapped
  rw [prog] at data
  have same := sameRows data
  obtain ⟨_,raw,refuted,translated⟩ := Rows.named ok.compared h.raw h.translated
  have cert := Finite.certify a.core _ a.ready h.finite
  rw [trace] at cert
  change NamedFailure _ (Named.trace ir xs) _ at translated
  rw [trace] at translated
  refine ⟨ss,req,rfl,typed,ok,⟨raw,refuted⟩,translated,⟨x,y,?_,cert⟩,same,data,?_⟩
  · change String.intercalate "::" site.written.key = _
    rw [h.key]
    rfl
  intro plain
  obtain ⟨replay,engine⟩ := SourceSem.checkReported_sound h.source
  refine ⟨rfl,plain,a.bound,a.bound.identity.2.2.1,a.crossed,a.agreement,ok.semantic,
    ⟨site,hit,h.atSite,rfl,rfl,?_⟩,h.atSite.2.2.1,names,sameLength same,replay,engine,
    SourceSem.replay_violation replay,B0.V1.unsafe_of_replay replay⟩
  have aligned := ok.semantic
  have eq : SourceSem.Outcome.agrees p.graph p.call.model a.layout.binding = true := by
    unfold SourceSem.Outcome.Agrees at aligned
    unfold SourceSem.Outcome.agrees
    split at aligned
    · simpa using aligned
    · contradiction
  exact Bool.and_eq_true_iff.mpr ⟨eq,h.source⟩

end B1.V1.Scheduled
