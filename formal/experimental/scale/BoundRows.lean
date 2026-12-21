import Chunks
import RustSearchChunks

/- Bind the imported groups to the actual packet before using their proof.
   The existing Kernel.validates retains all non-IR obligations and
   derives RowEvidence via the original validateRows success equation. -/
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

theorem Bound.validated (b : Bound p d) (a : Inputs p M) {ss : List SourceSem.Val}
    (shape : d.rows ≠ [] ∧ d.rows.Nodup ∧ d.rows.length = p.distinct)
    (mapped : sourceRows p.program d.rows = some ss)
    (exactTree : (Tree.ofList (ordered (coreRows p.program d.rows))).toList =
      ordered (coreRows p.program d.rows))
    (core : Finite.accepts a.core (.closure (Tree.ofList (ordered (coreRows p.program d.rows)))) = true)
    (source : SourceSem.checkSafe p.graph p.id.model ss = true) :
    RowEvidence p a p.answer (.closure d.rows.length) :=
  Kernel.validates a ⟨a.ir, a.loaded⟩ d.rows ss b.answer rfl shape mapped exactTree core
    (b.loaded a) source

#print axioms Bound.loaded
#print axioms Bound.validated
end F0029.Indexed
