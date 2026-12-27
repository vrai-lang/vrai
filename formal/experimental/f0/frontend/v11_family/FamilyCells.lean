import FamilySafe
import SymSound

/-!
# Finite cells for a cutoff view

A record or total map need not be enumerated as one large domain. Each field or
entry gets its own cells. Every concrete view has a simultaneous assignment,
including fields that a particular transition never reads.
-/

namespace F0.V11.Family.Cells
open Sym

structure Layout (α : Type) where
  doms : List Dom
  make : Nat → α

def Reads (ρ : Nat → V) (a : Nat) (ws : List V) : Prop :=
  ∀ i v, ws[i]? = some v → ρ (a + i) = v

def Covers {α β : Type} (f : (Nat → V) → α → β) (l : Layout α) (v : β) : Prop :=
  ∃ ws, Fill l.doms ws ∧ ∀ ρ a, Reads ρ a ws → f ρ (l.make a) = v

theorem assignment {l : Layout Sv} {v} (h : Covers Sv.inst l v) :
    ∃ ρ, (Cube.mk l.doms []).Sat ρ ∧ (l.make 0).inst ρ = v := by
  obtain ⟨ws, fill, ok⟩ := h
  let ρ := fun i : Nat => (ws[i]?).getD (V.bool false)
  have read : Reads ρ 0 ws := by
    intro i w e
    simp [ρ, e]
  refine ⟨ρ, ⟨?_, by simp⟩, ok ρ 0 read⟩
  intro i d e
  obtain ⟨w, eq, has⟩ := fill.nth (ρ := ρ) e
  rw [nth_get] at eq
  rwa [show ρ i = w by simpa using read i w eq]

theorem fill_append {ds es vs ws} (left : Fill ds vs) (right : Fill es ws) :
    Fill (ds ++ es) (vs ++ ws) ∧ ds.length = vs.length := by
  induction left with
  | nil => exact ⟨right, rfl⟩
  | int _ ih => exact ⟨.int ih.1, congrArg Nat.succ ih.2⟩
  | any _ ih => exact ⟨.any ih.1, congrArg Nat.succ ih.2⟩
  | cons h _ ih => exact ⟨.cons h ih.1, congrArg Nat.succ ih.2⟩

def cons (x : Layout Sv) (xs : Layout (List Sv)) : Layout (List Sv) :=
  ⟨x.doms ++ xs.doms, fun a => x.make a :: xs.make (a + x.doms.length)⟩

theorem covers_cons {x xs v vs} (h : Covers Sv.inst x v) (t : Covers insts xs vs) :
    Covers insts (cons x xs) (v :: vs) := by
  obtain ⟨ws, a, r⟩ := h
  obtain ⟨us, b, s⟩ := t
  obtain ⟨f, len⟩ := fill_append a b
  refine ⟨ws ++ us, f, ?_⟩
  intro ρ i read
  have left : Reads ρ i ws := by
    intro j w e
    exact read j w (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1])
  have right : Reads ρ (i + x.doms.length) us := by
    intro j w e
    rw [len, Nat.add_assoc]
    apply read
    rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [cons, insts, r ρ i left, s ρ _ right]

def nil : Layout (List Sv) := ⟨[], fun _ => []⟩
theorem covers_nil : Covers insts nil [] := ⟨[], .nil, fun _ _ _ => rfl⟩

def entries (x : Layout Sv) : Nat → Nat → Layout (List Sv)
  | _, 0 => nil
  | a, n + 1 => cons ⟨x.doms, fun i => .con 0 [.val (atomV a), x.make i]⟩ (entries x (a + 1) n)

theorem covers_entries {vs x} (h : ∀ v ∈ vs, Covers Sv.inst x v) :
    ∀ {a n ws}, ws ∈ tabs vs a n → Covers insts (entries x a n) ws
  | _, 0, ws, m => by
    obtain rfl : ws = [] := List.mem_singleton.mp m
    exact covers_nil
  | a, n + 1, _, m => by
    obtain ⟨v, mem, t⟩ := List.mem_flatMap.mp m
    obtain ⟨ws, tail, rfl⟩ := List.mem_map.mp t
    refine covers_cons ?_ (covers_entries h tail)
    obtain ⟨us, f, r⟩ := h v mem
    refine ⟨us, f, fun ρ i read => ?_⟩
    exact congrArg (pairOf (atomV a)) (r ρ i read)

def wrap (f : List Sv → Sv) (xs : Layout (List Sv)) : Layout Sv :=
  ⟨xs.doms, fun a => f (xs.make a)⟩

mutual
def layout (k : Nat) : Sh → Layout Sv
  | .data [ss] => wrap (.con 0) (fields k ss)
  | .table s => wrap .list (entries (layout k s) 0 k)
  | .keyed m s => wrap .list (entries (layout k s) 0 m)
  | s => ⟨[.fin (values k s)], Sv.cell⟩
def fields (k : Nat) : List Sh → Layout (List Sv)
  | [] => nil
  | s :: ss => cons (layout k s) (fields k ss)
end

theorem covers_cell {vs : List V} {v} (m : v ∈ vs) :
    Covers Sv.inst ⟨[.fin vs], Sv.cell⟩ v := by
  refine ⟨[v], .cons m .nil, fun ρ a read => ?_⟩
  exact read 0 v rfl

theorem covers_map {vs x n v} (h : ∀ v ∈ vs, Covers Sv.inst x v)
    (m : v ∈ (tabs vs 0 n).map V.list) : Covers Sv.inst (wrap .list (entries x 0 n)) v := by
  obtain ⟨ws, mem, rfl⟩ := List.mem_map.mp m
  obtain ⟨us, f, r⟩ := covers_entries h mem
  exact ⟨us, f, fun ρ i read => congrArg V.list (r ρ i read)⟩

mutual
theorem covers_layout (k : Nat) : ∀ s v, v ∈ values k s → Covers Sv.inst (layout k s) v
  | .data [ss], _, m => by
    simp only [values, valuesAt, List.append_nil, List.mem_map] at m
    obtain ⟨ws, m, rfl⟩ := m
    obtain ⟨us, f, r⟩ := covers_fields k ss ws m
    exact ⟨us, f, fun ρ i read => congrArg (V.con 0) (r ρ i read)⟩
  | .table s, _, m => covers_map (covers_layout k s) m
  | .keyed _ s, _, m => covers_map (covers_layout k s) m
  | .data [], _, m | .data (_ :: _ :: _), _, m | .bool, _, m | .atom, _, m | .set _, _, m => covers_cell m
theorem covers_fields (k : Nat) : ∀ ss ws, ws ∈ valuesAll k ss → Covers insts (fields k ss) ws
  | [], ws, m => by
    obtain rfl : ws = [] := List.mem_singleton.mp m
    exact covers_nil
  | s :: ss, _, m => by
    obtain ⟨v, mem, t⟩ := List.mem_flatMap.mp m
    obtain ⟨ws, tail, rfl⟩ := List.mem_map.mp t
    exact covers_cons (covers_layout k s v mem) (covers_fields k ss ws tail)
end

end F0.V11.Family.Cells
