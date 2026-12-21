import BoundRows
import B0V1Packet

/- The same checked packet as frozen B0. Decompose the closure branch
   without reducing validateRows or checkSafe a second time. -/
namespace F0029.Indexed
open RustSearch B0 B0.V1

abbrev ReadingFor (p : Packet) :=
  {q : Reading // SpecB0 p.graph p.id.model q ∧ Within installed q}

def selectReading (p : Packet) : Option (ReadingFor p) :=
  match h : classify installed p.graph p.id.model with
  | .ok q => some ⟨q, classify_ok.mp h⟩
  | .excluded _ => none

private theorem sameCount {ir xs cs ss} (h : SameRows ir xs cs ss) : ss.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Bound.sourcePacket {p : Packet} {d : Proposal}
    {c : Machine.Checked p.graph p.id.model} {ss : List SourceSem.Val}
    (b : Bound p d) (plain : ordinary p.graph p.id.model)
    (q : ReadingFor p) (a : RustSearch.Inputs p c.model)
    (made : Machine.produce p.graph p.id.model = some c)
    (inventory : aligned p q.val = true)
    (layout : Layout p.graph.entry q.val (sites p) a.binding)
    (agree : SourceSem.Outcome.agrees p.graph p.id.model a.binding = true)
    (ne : d.rows ≠ []) (mapped : sourceRows p.program d.rows = some ss)
    (safe : SourceSem.checkSafe p.graph p.id.model ss = true)
    (rows : RowEvidence p a p.answer (.closure d.rows.length)) :
    CheckedPacket contract p (.closure d.rows.length) := by
  have derived : Derived q.val c := by
    obtain ⟨other, h⟩ := derive plain q.property.1 q.property.2
    cases Option.some.inj (made.symm.trans h.produced)
    exact h
  have len := sameCount (sameRows mapped)
  have inhabited : ss ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at len
    exact ne (List.length_eq_zero_iff.mp len.symm)
  let s : _root_.Scope.Receipt SourceSem.Val := ⟨a.binding, .closure ss⟩
  refine ⟨b.eligible, q.val, c, derived, inventory, a,
    Option.some.inj (a.produced.symm.trans made), rows, s, ?_, certify derived ?_⟩
  · simp [project, b.answer, mapped, s]
  · unfold sourceOK
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨layout, a.engine, ?_⟩, ?_⟩
    · exact ⟨len, inhabited⟩
    · change (decide (_root_.Scope.Bound B0.V1.limits p.graph p.call a.binding) && true &&
        (SourceSem.Outcome.agrees p.graph p.id.model a.binding &&
         SourceSem.checkSafe p.graph p.id.model ss)) = true
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true a.bound, rfl⟩,
        Bool.and_eq_true_iff.mpr ⟨agree, safe⟩⟩

#print axioms Bound.sourcePacket
end F0029.Indexed
