import QExclusions

namespace F0.V11.QInd
open Sym

/-- Test unchanged cells before traversing their finite domains. A mark
depends on another cell, so it always needs a fresh membership check. -/
def sameCell (i : Nat) : Sv → Bool
  | .cell j => Nat.beq i j
  | _ => false

theorem sameCell_sound {i s} (ρ : Nat → V) (h : sameCell i s = true) : Sv.inst ρ s = ρ i := by
  cases s <;> try contradiction
  exact congrArg ρ (Nat.beq_eq.mp h).symm

/-- A constructor applied to a finite cell can be checked against the
target domain without deciding its argument and replaying the step. -/
def enrolled (c : Cube) (σ : List Sv) (d : Dom) (s : Sv) : Bool :=
  match d, s with
  | .fin vs, .con k [.cell i] =>
    match nth c.doms i with
    | some (.fin xs) => xs.all fun x => mem (.con k [x]) vs
    | _ => false
  | _,_ => c.inDom σ d s

theorem enrolled_sound {c : Cube} {ρ σ d s} (sc : c.Sat ρ)
    (ok : enrolled c σ d s = true) : d.Has (assign σ ρ) (s.inst ρ) := by
  unfold enrolled at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i xs eq
    exact mem_iff.mp (List.all_eq_true.mp ok _ (sc.1 _ _ eq))
  · exact inDom_sound sc ok

def delta (c : Cube) (σ : List Sv) : Nat → List Dom → List Sv → Bool
  | _, [], [] => true
  | i,d :: ds,s :: ss =>
    (match d with
     | .fin _ => sameCell i s || enrolled c σ d s
     | _ => enrolled c σ d s) && delta c σ (i+1) ds ss
  | _,_,_ => false

theorem delta_at {c : Cube} {σ : List Sv} {ρ} (sc : c.Sat ρ) :
    ∀ {i ds ss}, delta c σ i ds ss = true → ∀ {j d}, nth ds j = some d →
    d.Has ρ (ρ (i+j)) → ∃ s, nth ss j = some s ∧ d.Has (assign σ ρ) (s.inst ρ)
  | _, [], _, _, _, _, h => by cases h
  | _, _ :: _, [], h, _, _, _ => by cases h
  | i, d :: ds, s :: ss, h, 0, _, e => by
    cases e
    intro sat
    refine ⟨s,rfl,?_⟩
    have a := (Bool.and_eq_true_iff.mp h).1
    cases d with
    | fin vs =>
      rcases Bool.or_eq_true_iff.mp a with same | dom
      · rw [sameCell_sound ρ same]; exact sat
      · exact enrolled_sound sc dom
    | _ => exact enrolled_sound sc a
  | i, _ :: ds, _ :: ss, h, j+1, d, e => by
    rw [show i+(j+1) = i+1+j by omega]
    exact delta_at sc (Bool.and_eq_true_iff.mp h).2 (ds:=ds) (ss:=ss) (j:=j) e

theorem delta_sound {c dom : Cube} {ρ σ} (sc : c.Sat ρ) (sat : dom.Sat ρ)
    (empty : dom.facts = []) (ok : delta c σ 0 dom.doms σ = true) : dom.Sat (assign σ ρ) := by
  constructor
  · intro i d e
    obtain ⟨s,eq,pass⟩ := delta_at sc ok e (Nat.zero_add i |>.symm ▸ sat.1 i d e)
    simp only [assign,eq]
    exact pass
  · simp [empty]

def keeps (c : Cube) (σ : List Sv) (ps : List FactPair) (x : FactPair) : Bool :=
  match nth σ x.1.1, nth σ x.2.1 with
  | some a, some b => sameCell x.1.1 a && sameCell x.2.1 b || exclude c σ ps x
  | _,_ => false

theorem kept_free {c : Cube} {ρ σ ps} (sc : c.Sat ρ) (free : Free ps ρ)
    (ok : ps.all (keeps c σ ps) = true) : Free ps (assign σ ρ) := by
  intro x m
  have pass := List.all_eq_true.mp ok x m
  unfold keeps at pass
  split at pass <;> try contradiction
  rename_i a b ha hb
  rcases Bool.or_eq_true_iff.mp pass with same | sep
  · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp same
    simp only [assign, ha, hb, sameCell_sound ρ l, sameCell_sound ρ r]
    exact free x m
  · exact exclude_sound sc free sep

end F0.V11.QInd
