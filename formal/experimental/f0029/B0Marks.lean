import B0Elaborate
import FamilyBodies
import Pipeline.Surface.Tr.FragmentBlocks

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface.Tr.Fragment (FreshType saveType)

/-- The only tables changed by a B0 expression. -/
structure Marks where
  trace : Array (String × Span × Ty)
  plain : Std.HashMap (Nat × Nat × Nat) Ty
  mono : Std.HashMap (String × Nat × Nat × Nat) Ty

def Marks.put (a : Marks) (st : St) : St :=
  {st with typed := a.trace, tyAt := a.plain, monoTy := a.mono}

def Marks.free (a : Marks) (p : Span) : Prop :=
  a.plain.get? (0,p.lo,p.hi) = none ∧ ∀ k, a.mono.get? (k,0,p.lo,p.hi) = none

def Marks.read (a : Marks) (k : String) (p : Span) :=
  (a.mono.get? (k,0,p.lo,p.hi)).orElse fun _ => a.plain.get? (0,p.lo,p.hi)

def Marks.add (a : Marks) (st : St) (k : String) (p : Span) (t : Ty) :=
  if st.synthetic then {a with mono := a.mono.insert (k,0,p.lo,p.hi) t}
  else {a with plain := a.plain.insert (0,p.lo,p.hi) t, trace := a.trace.push (st.units[0]!.path,p,t)}

structure Clear (a : Marks) (xs : List Span) : Prop where
  nd : xs.Nodup
  empty : ∀ p ∈ xs, a.free p

structure Keeps (xs : List Span) (a b : Marks) : Prop where
  empty : ∀ p, p ∉ xs → a.free p → b.free p
  read : ∀ k p, p ∉ xs → b.read k p = a.read k p

structure Saved (k : String) (xs need : List Span) (a b : Marks) extends Keeps xs a b where
  subset : need ⊆ xs
  hit : ∀ p ∈ need, b.read k p = some (.def_ 0)

variable {a b c : Marks} {xs ys us vs : List Span} {k : String} {p : Span}

theorem Clear.left (h : Clear a (xs ++ ys)) : Clear a xs :=
  ⟨(List.nodup_append.mp h.nd).1, (List.forall_mem_append.mp h.empty).1⟩

theorem Clear.right (h : Clear a (xs ++ ys)) : Clear a ys :=
  ⟨(List.nodup_append.mp h.nd).2.1, (List.forall_mem_append.mp h.empty).2⟩

theorem Clear.tail (h : Clear a (p :: xs)) : Clear a xs :=
  ⟨(List.nodup_cons.mp h.nd).2,(List.forall_mem_cons.mp h.empty).2⟩

theorem Keeps.after (h : Keeps xs a b) (fr : Clear a (xs ++ ys)) : Clear b ys := by
  refine ⟨fr.right.nd,fun p hp => h.empty p ?_ (fr.right.empty p hp)⟩
  exact fun hx => (List.nodup_append.mp fr.nd).2.2 p hx p hp rfl

theorem Keeps.seq (h : Keeps xs a b) (i : Keeps ys b c) : Keeps (xs ++ ys) a c := by
  constructor
  · exact fun p hp e => i.empty p (fun m => hp (List.mem_append_right _ m))
      (h.empty p (fun m => hp (List.mem_append_left _ m)) e)
  · intro k p hp
    rw [i.read k p (fun m => hp (List.mem_append_right _ m)),
      h.read k p (fun m => hp (List.mem_append_left _ m))]

theorem Saved.nil (a : Marks) (k) : Saved k [] [] a a :=
  ⟨⟨fun _ _ h => h, fun _ _ _ => rfl⟩,List.Subset.refl _,by simp⟩

theorem Saved.seq (h : Saved k xs us a b) (i : Saved k ys vs b c)
    (fr : Clear a (xs ++ ys)) : Saved k (xs ++ ys) (us ++ vs) a c := by
  refine ⟨h.toKeeps.seq i.toKeeps,fun _ m => List.mem_append.mpr
    ((List.mem_append.mp m).imp (fun j => h.subset j) (fun j => i.subset j)),
    List.forall_mem_append.mpr ⟨?_,i.hit⟩⟩
  intro p hp
  rw [i.read k p (fun hy => (List.nodup_append.mp fr.nd).2.2 p (h.subset hp) p hy rfl),h.hit p hp]

theorem Marks.keep (st : St) (a : Marks) (k : String) (p : Span) (t : Ty) :
    Keeps [p] a (a.add st k p t) := by
  have ne (q : Span) (h : q ∉ [p]) : (p.lo,p.hi) ≠ (q.lo,q.hi) := by
    cases p; cases q; simp_all [ne_eq]; grind
  constructor
  · intro q h e
    have z := ne q h
    unfold Marks.add
    split <;> simpa [Marks.free,z,Std.HashMap.mem_insert] using e
  · intro j q h
    have z := ne q h
    unfold Marks.add
    split <;> simp [Marks.read,Std.HashMap.getElem?_insert,z]

theorem Saved.root (h : Saved k xs us a b) (fr : Clear a (p :: xs)) : b.free p :=
  h.empty p (List.nodup_cons.mp fr.nd).1 (fr.empty p (.head _))

theorem Saved.more (h : Saved k xs us a b) (fr : Clear a (p :: xs)) (st : St) :
    Saved k (p :: xs) us a (b.add st k p .bool) := by
  have keep := Marks.keep st b k p .bool
  refine ⟨?_,fun q hq => .tail _ (h.subset hq),?_⟩
  · have a := h.toKeeps.seq keep
    exact ⟨fun q e => a.empty q (by simpa [or_comm] using e),
      fun j q e => a.read j q (by simpa [or_comm] using e)⟩
  · intro q hq
    have ne : q ∉ [p] := fun e => (List.nodup_cons.mp fr.nd).1
      ((List.mem_singleton.mp e) ▸ h.subset hq)
    rw [keep.read _ _ ne,h.hit _ hq]

theorem Saved.record (h : Saved k xs us a b) (fr : Clear a (p :: xs)) (st : St) :
    Saved k (p :: xs) (p :: us) a (b.add st k p (.def_ 0)) := by
  have keep := Marks.keep st b k p (.def_ 0)
  refine ⟨?_,List.cons_subset_cons _ h.subset,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
  · have a := h.toKeeps.seq keep
    exact ⟨fun q e => a.empty q (by simpa [or_comm] using e),
      fun j q e => a.read j q (by simpa [or_comm] using e)⟩
  · have e := (h.root fr).2 k
    simp only [Std.HashMap.get?_eq_getElem?] at e
    unfold Marks.add
    split <;> simp [Marks.read,e]
  · intro q hq
    have ne : q ∉ [p] := fun e => (List.nodup_cons.mp fr.nd).1
      ((List.mem_singleton.mp e) ▸ h.subset hq)
    rw [keep.read _ _ ne,h.hit _ hq]

structure Active (st : St) (k : String) : Prop where
  cur : st.cur = 0
  record : st.record = true
  mono : st.inMono = false
  within : st.within = some k

theorem Active.slot {st} (h : Active st k) (e : a.free p) : FreshType (a.put st) k p := by
  refine ⟨h.record,h.mono,h.within,?_,?_⟩ <;> simp only [Marks.put,h.cur,e.1,e.2]

theorem Active.save {st} (h : Active st k) (a : Marks) (p : Span) (t : Ty) :
    saveType (a.put st) k p t = (a.add st k p t).put st := by
  cases m : st.synthetic <;> simp [Marks.add,Marks.put,saveType,h.cur,m]

end F0029.B0
