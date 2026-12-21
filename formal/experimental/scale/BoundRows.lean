import Chunks
import RustSearch

/- Bind the imported groups to the actual packet before using their proof.
   No second row validator. All non-IR premises are checks made by the
   existing validator, whose exact success equation is the conclusion. -/
namespace F0029.Indexed
open Pipeline RustSearch

structure Bound (p : Packet) (d : Proposal) : Prop where
  eligible : CertifiedRun.continuationFree p.program = true
  program : d.program = p.program
  answer : p.answer = .closure d.rows
  accepted : ∃ c, SpockIR.Ctx.load d.program = .ok c ∧ CertifiedRun.cover c d.rows = .ok ()

variable {p : Packet} {d : Proposal} {M : Model}

theorem Bound.loaded (b : Bound p d) (a : Inputs p M) :
    CertifiedRun.cover a.ir d.rows = .ok () := by
  obtain ⟨c, load, ok⟩ := b.accepted
  rw [b.program, a.loaded] at load
  cases load
  exact ok

private theorem pass {P : Prop} [Decidable P] (h : P) (why : String) :
    requireFact why P = .ok ⟨h⟩ := by simp [requireFact, h]

private theorem unitOk {r : Except String Unit} (h : r = .ok ()) :
    checkedUnit r = .ok ⟨h⟩ := by cases h; rfl

private theorem someOk {α : Type} {r : Option α} {x : α}
    (h : r = some x) (why : String) : checkedSome why r = .ok ⟨x,h⟩ := by cases h; rfl

theorem Bound.validated (b : Bound p d) (a : Inputs p M) {ss : List SourceSem.Val}
    (shape : d.rows ≠ [] ∧ d.rows.Nodup ∧ d.rows.length = p.distinct)
    (mapped : sourceRows p.program d.rows = some ss)
    (exactTree : (Tree.ofList (ordered (coreRows p.program d.rows))).toList =
      ordered (coreRows p.program d.rows))
    (core : Finite.accepts a.core (.closure (Tree.ofList (ordered (coreRows p.program d.rows)))) = true)
    (source : SourceSem.checkSafe p.graph p.id.model ss = true) :
    ∃ out, validateRows p a p.answer = .ok out ∧ out.val = .closure d.rows.length := by
  rw [b.answer]
  simp only [validateRows, pass shape, unitOk (b.loaded a), someOk mapped,
    pass exactTree, pass core, pass source, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl⟩

#print axioms Bound.loaded
#print axioms Bound.validated
end F0029.Indexed
