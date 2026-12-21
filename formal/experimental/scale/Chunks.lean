import Indexed
import CertifiedRun.Cover

/- The table is checked against the original packet, in order and with
   repetitions. Proving one block always checks against the whole table. -/
namespace F0029.Indexed
open SpockIR Certificate273

structure Proposal where
  program : Program
  rows : List Val
  table : Table
  starts : List Addr
  hints : List (List (List Addr))

def checked (c : Ctx) (t : Table) : List Val → List (List Addr) → Bool
  | [], [] => true
  | x :: xs, js :: rest =>
      CertifiedRun.row c x && targets t ((oracle c).succ x) js && checked c t xs rest
  | _, _ => false

theorem checked_sound {c : Ctx} {t : Table} {xs : List Val} {hs : List (List Addr)}
    (h : checked c t xs hs = true) :
    ∀ x ∈ xs, CertifiedRun.row c x = true ∧ ∀ y ∈ (oracle c).succ x, y ∈ t.flatten := by
  induction xs generalizing hs with
  | nil => simp
  | cons x xs ih =>
    cases hs with
    | nil => cases h
    | cons js rest =>
      simp only [checked, Bool.and_eq_true] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨h.1.1, targets_mem h.1.2⟩
      · exact ih h.2 v hv

def first (d : Proposal) : Bool :=
  match Ctx.load d.program with
  | .error _ => false
  | .ok c =>
    (c.prog.model.assumptions.all fun f => holds (Pipeline.IR.closedPred c f)) &&
      CertifiedRun.initial c && targets d.table (oracle c).inits d.starts

def piece (d : Proposal) (i : Nat) : Bool :=
  match Ctx.load d.program, d.table[i]?, d.hints[i]? with
  | .ok c, some xs, some js => checked c d.table xs js
  | _, _, _ => false

def suffix (d : Proposal) (k : Nat) : Prop :=
  ∀ i, k ≤ i → i < d.table.length → piece d i = true

theorem cons {d : Proposal} {k : Nat} (one : piece d k = true)
    (rest : suffix d (k + 1)) : suffix d k := by
  intro i le hi
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact one
  · exact rest i lt hi

theorem endSuffix {d : Proposal} {k : Nat} (h : d.table.length = k) : suffix d k := by
  intro i le hi
  rw [h] at hi
  exact False.elim (Nat.not_lt_of_ge le hi)

/-- Recover the check consumed by validateRows, including the executable
    assumptions, initial and row tests, before taking its safety corollary. -/
theorem accepts {d : Proposal} (exactRows : d.table.flatten = d.rows)
    (init : first d = true) (all : suffix d 0) :
    ∃ c, Ctx.load d.program = .ok c ∧ CertifiedRun.cover c d.rows = .ok () := by
  unfold first at init
  cases e : Ctx.load d.program with
  | error => rw [e] at init; cases init
  | ok c =>
    rw [e] at init
    simp only [Bool.and_eq_true] at init
    have each : ∀ x ∈ d.table.flatten, CertifiedRun.row c x = true ∧
        ∀ y ∈ (oracle c).succ x, y ∈ d.table.flatten := by
      intro x hx
      obtain ⟨block, hb, hm⟩ := List.mem_flatten.mp hx
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
      have ok := all i (Nat.zero_le i) lt
      unfold piece at ok
      cases hints : d.hints[i]? with
      | none => rw [e, hi, hints] at ok; cases ok
      | some js =>
        rw [e, hi, hints] at ok
        exact checked_sound (c := c) (t := d.table) (xs := block) (hs := js) ok x hm
    rw [← exactRows]
    have closed := closure_of_mem (c := c) (targets_mem init.2) (fun x hx => (each x hx).2)
    have rows : d.table.flatten.all (CertifiedRun.row c) = true :=
      List.all_eq_true.mpr fun x hx => (each x hx).1
    refine ⟨c, rfl, ?_⟩
    simp only [CertifiedRun.cover, init.1.1, init.1.2, closed, rows]
    rfl

theorem assemble {d : Proposal} (exactRows : d.table.flatten = d.rows)
    (init : first d = true) (all : suffix d 0) :
    ∃ c, Ctx.load d.program = .ok c ∧ CertifiedRun.CoverOK c d.rows := by
  obtain ⟨c, load, ok⟩ := accepts exactRows init all
  exact ⟨c, load, CertifiedRun.cover_ok ok⟩

theorem safety {d : Proposal}
    (h : ∃ c, Ctx.load d.program = .ok c ∧ CertifiedRun.CoverOK c d.rows) :
    ∃ c, Ctx.load d.program = .ok c ∧
      (∀ x, Pipeline.Lowering.IRReach c x → x ∈ d.rows) ∧ Pipeline.Lowering.IRSafe c := by
  obtain ⟨c, load, ok⟩ := h
  exact ⟨c, load, CertifiedRun.safe ok⟩

#print axioms accepts
#print axioms assemble
#print axioms safety
end F0029.Indexed
