import ReadBackReach
import ReadBackObserved

namespace F0029.RustSearch.ReadBack.Tests
open Views Pipeline Pipeline.Lowering

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 40

/-- Keep the read-back comparison tied to the same original graph,
    selection, production translation, declaration sites and request.
    This is a packet theorem. It has no result or receipt field. -/
def Anchored {p : Packet} (d : Views p) (b : _root_.Scope.Binding) : Prop :=
  p.graph = SourceSem.Fixtures.writeRead ∧ admit p = some d.a ∧
  Produced d.a d.e ∧ BoundProjection p d.e b ∧
  ∃ t : Translated d.a d.prod, ∃ st, t.agreement.recorded.st = st ∧
    ∃ sites, ∃ inv : Keyed.Inventory d.a d.e st t.full sites, inv.bound = b

theorem anchoredTail : Anchored good TailTranslation.src.1 :=
  ⟨tailInput.exactGraph,tailInput.checked,tailProduced,tailProjection,
    tailTranslated,_,TailTranslation.exactState,tailWire.2,TailTranslation.inventory,rfl⟩

theorem anchoredZero : Anchored bad ZeroTranslation.src.1 :=
  ⟨zeroInput.exactGraph,zeroInput.checked,zeroProduced,zeroProjection,
    zeroTranslated,_,ZeroTranslation.exactState,zeroWire.2,ZeroTranslation.inventory,rfl⟩

theorem completeTail : good.Complete :=
  good.finish beginnings.1 (by decide +kernel) (by decide +kernel) allTail

theorem tailRows :
    tail.answer = .closure (raw tail.answer) ∧
    good.pairs.length = 13 ∧
    (raw tail.answer).Nodup ∧ (good.a.initial :: good.a.more).Nodup ∧
    (coreRows tail.program (raw tail.answer)).Nodup ∧
    good.pairs.map (fun z => (good.edges z).length) =
      List.replicate 7 2 ++ List.replicate 6 0 := by
  exact ⟨by kernel_rfl, by decide +kernel⟩

/-- The original relation quantifies over all reachable states. This
    proof needs no hypothesis that a particular search found them. -/
theorem tailTransitions {y} (h : SourceSem.Reachable good.a.ctx [good.a.initial] y) :
    ∃ x, (x,y) ∈ good.pairs ∧ good.AtRow x y true ∧
      (good.edges (x,y)).map Prod.fst = good.outputs x ∧
      (good.edges (x,y)).map Prod.snd = SourceSem.successors good.a.ctx y ∧
      ∀ w ∈ good.edges (x,y), w ∈ good.pairs ∧ good.Reached w := by
  obtain ⟨x,m⟩ := completeTail.source h
  have a := completeTail.agreement _ m
  obtain ⟨fst,snd,closed⟩ := completeTail.full.2.2.2 _ m
  obtain ⟨_,_,_,_,_,_,same,_⟩ := good.unpack a
  exact ⟨x,m,a,fst,snd.trans same.symm,
    fun w mem => ⟨closed w mem,completeTail.reachable w (closed w mem)⟩⟩

/-- Obtain the failing position from the chronological packet. Do not
    use the cover or substitute a freshly discovered path. -/
def lastZero := bad.pairs[1]'(by decide +kernel)

theorem zeroRows :
    zero.answer = .invariant "State::read_back" [bad.a.first,lastZero.1] ∧
    bad.pairs = [bad.start,lastZero] ∧
    bad.a.more = [lastZero.2] ∧
    (bad.edges bad.start).head? = some lastZero ∧
    (bad.edges bad.start).length = 2 ∧
    (bad.edges lastZero).length = 2 := by
  exact ⟨by kernel_rfl, by decide +kernel⟩

theorem zeroTrace :
    bad.AtRow bad.a.first bad.a.initial true ∧
    lastZero ∈ bad.edges bad.start ∧
    SourceSem.IsTrace bad.a.ctx [bad.a.initial] [lastZero.2,bad.a.initial] ∧
    bad.Reached lastZero ∧ bad.AtRow lastZero.1 lastZero.2 false := by
  have results := bothZero
  rw [zeroRows.2.1, List.map_cons, List.map_cons, List.map_nil] at results
  have ok := (bad.check_iff).mp (Prod.mk.inj (List.cons.inj results).1).1
  have fail := (bad.check_iff).mp (Prod.mk.inj (List.cons.inj (List.cons.inj results).2).1).2
  have edge := List.mem_of_mem_head? (show lastZero ∈ (bad.edges bad.start).head? from zeroRows.2.2.2.1)
  obtain ⟨_,_,_,_,_,_,same,_⟩ := bad.unpack ok
  refine ⟨ok,edge,⟨List.mem_cons_self,?_⟩,bad.advance (bad.first beginnings.2 ok) ok edge,fail⟩
  unfold SourceSem.Follows
  rw [same]
  exact (List.of_mem_zip edge).2

/-- The second row of the retained violation is the first raw yield.
    This does not attest to callbacks performed after the failure. -/
theorem yieldZero : bad.FirstYield bad.start lastZero :=
  bad.firstYield (z := bad.start) zeroTrace.1 zeroRows.2.2.2.1

run_cmd do
  audit [``Views.first, ``Views.advance, ``Views.earlier_sound, ``Views.finish,
    ``Complete.source, ``Complete.ir, ``Complete.projected, ``Complete.core, ``Complete.production,
    ``Views.firstYield, ``anchoredTail, ``anchoredZero, ``completeTail, ``tailRows,
    ``tailTransitions, ``zeroRows, ``zeroTrace, ``yieldZero]
  IO.println "PASS exact tail transitions and retained zero trace only, no issuance"

end F0029.RustSearch.ReadBack.Tests
