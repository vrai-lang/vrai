import B1RowList
import B1V1Named

namespace B1.V1.RowAdapter
open Surface F0029 Scheduled

variable {g : Graph} {c : _root_.Scope.Invocation} {a : Admission g c}
  {ir : SpockIR.Ctx} {xs : List SpockIR.Val} {i : Nat} {r : Site}
  {x y : String} {ss : List SourceSem.Val}

-- This downstream adapter retains the independent four-way check.
-- Its order agreement comes from the source checker, never from a
-- successful finite replay or the equivalence in Exact.engine alone.
structure Linked (a : Admission g c) (ir : SpockIR.Ctx) (xs : List SpockIR.Val)
    (i : Nat) (r : Site) (x y : String) (ss : List SourceSem.Val) : Prop where
  original : Replayed a ir xs i r x y ss
  projection : Projection a.header ir.prog xs ss
  exactRows : Violation.Exact a.header a.candidate c a.core i r.physical x y
    (Named.trace ir xs) ss
  occurrence : a.header.inv.invariants[i]?.map _root_.Scope.OccId.of = some r.written
  agree : SourceSem.agreeAt g c.model ss = true
  engine : SourceSem.EngineNames g c.model ss (.predicateFalse r.physical)

theorem bridge (ok : aligned a.header ir.prog xs = true)
    (replay : Replayed a ir xs i r x y ss) : Linked a ir xs i r x y ss := by
  obtain ⟨vs,rows⟩ := project ok
  have eq := Option.some.inj (rows.read.symm.trans replay.mapped)
  subst vs
  have path := Violation.captured a.spec a.room replay.finite rows.each replay.mapped
  refine ⟨replay,rows,path,?_,path.engine.mp replay.source,
    (SourceSem.checkReported_sound replay.source).2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,o,_,_,_,atO,_,_,binding,_⟩ := path.site
  have site := replay.atSite.2.2.2.2.2
  unfold Admission.layout at site
  rw [binding] at site
  rw [atO,Option.map_some]
  exact congrArg some (_root_.Scope.SourceFailure.invariant.inj (Option.some.inj site))

-- The existing check retains #608 and the lowering comparison. Keep
-- them at this outer boundary, out of the general projection lemma.
theorem checked (ok : aligned a.header ir.prog xs = true) (accepted : check a ir xs i = true) :
    Required a ir xs i ∧ ∃ r x y ss, Linked a ir xs i r x y ss := by
  have evidence := required accepted
  obtain ⟨_,_,_,_,replay⟩ := evidence.rows
  exact ⟨evidence,_,_,_,_,bridge ok replay⟩

#print axioms bridge
#print axioms checked
end B1.V1.RowAdapter
