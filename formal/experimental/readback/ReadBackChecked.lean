import ReadBackInventory

namespace F0029.RustSearch.ReadBack
open _root_.Surface.Check (checkModel St)
open Pipeline Pipeline.Surface Pipeline.Lowering

/-- Both modes run on the packet's actual graph and selector. The recorded
    state is the full state produced by the checker, including the exact
    operation table in the order required by the independent reader. -/
structure Agreement {p : Packet} (a : Admission p) where
  plain : St
  unrecorded : checkModel p.graph p.id.model false = .ok plain
  recorded : Recorded a
  recording : checkModel p.graph p.id.model true = .ok recorded.st

/-- Exact candidate identity is stronger than the comparison used by
    F0020. Both are required, on the same admission and same Rust IR. -/
structure Translated {p : Packet} (a : Admission p) (m : Model) where
  agreement : Agreement a
  full : Tr.TFull
  produced : Tr.trFull agreement.recorded.st = .ok full
  accepted : Tr.accept p.graph p.id.model = .ok full
  same : full.model.M = m
  lowered : checkLowering a.ir m = true

/-- One source selection shared with the independent admission. Neither
    the production translation nor the Rust IR is a projection input. -/
def Produced {p : Packet} (a : Admission p) (e : Keyed.Evidence p.graph p.id.model) : Prop :=
  Keyed.produce p.graph p.id.model = some e ∧ e.layout = a.layout ∧
    e.core.model.Typed e.core.source.plan.state.core

theorem Agreement.determines {p : Packet} {a : Admission p} (h : Agreement a)
    {st : St} (run : Front.run p.graph p.id.model = .ok st) :
    st.effects = bindingOf a.layout := by
  rw [Except.ok.inj (run.symm.trans h.recorded.produced)]
  exact h.recorded.exactTable

theorem Translated.fromIR {p : Packet} {a : Admission p} {m}
    (t : Translated a m) :
    SpockIR.Ctx.load p.program = .ok a.ir ∧ m.Typed t.full.model.S ∧
      checkLowering a.ir t.full.model.M = true ∧ (IRSafe a.ir → SafeC m) := by
  refine ⟨a.loadedIR, ?_, ?_, checkLowering_sound t.lowered⟩
  · have typed := Tr.accept_typed t.accepted
    rw [t.same] at typed
    exact typed
  · rw [t.same]
    exact t.lowered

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

end F0029.RustSearch.ReadBack
