import QDelta
import QDrain

/-!
A stage assigns a natural number to the current value of a field. Zero
must imply the requested response. While positive, no next step may
increase the stage and an enabled fair clause must strictly decrease it.
-/
namespace F0.V11.QInd
open Sym

structure Stage where
  path : Path
  levels : List (V × Nat)
  clause : Nat

def Stage.lookup (s : Stage) (v : V) : Nat :=
  ((s.levels.find? fun x => v.same x.1).map Prod.snd).getD 0

def Stage.rank (s : Stage) (v : V) := s.lookup (project s.path v)

def Stage.atState (s : Stage) (c : Cube) (v : Sv) : Sx Nat :=
  match select c s.path v with
  | none => .need .stuck
  | some x => match x.known c with
    | some y => .ok (s.lookup y)
    | none => undecided c [x]

theorem stage_sound {s : Stage} {c : Cube} {ρ v n} (sc : c.Sat ρ)
    (h : s.atState c v = .ok n) : s.rank (v.inst ρ) = n := by
  unfold Stage.atState at h
  split at h <;> try contradiction
  rename_i x sel
  split at h
  · rename_i y eq
    cases h
    rw [Stage.rank, selected sc sel, known_sound sc eq]
  · unfold undecided at h
    split at h <;> contradiction

def unlessImpossible (ps : List FactPair) (c : Cube) : Sx Bool → Sx Bool
  | .ok true => .ok true
  | .need why => .need why
  | _ => .ok (impossible c ps)

theorem possible_ok {c : Cube} {ρ ps z} (sc : c.Sat ρ) (free : Free ps ρ)
    (ok : unlessImpossible ps c z = .ok true) : z = .ok true := by
  cases z with
  | ok x => cases x <;> simp [unlessImpossible, possible sc free] at ok ⊢
  | _ => simp [unlessImpossible, possible sc free] at ok

def Stage.kept (s : Stage) (ps : List FactPair) (c : Cube) (v w : Sv) : Bool :=
  match select c s.path v, select c s.path w with
  | some x, some y =>
    c.equal x y || verify (fun d => unlessImpossible ps d <|
      (s.atState d v).bind fun n => if n == 0 then .ok true else
      (s.atState d w).bind fun m => .ok (Nat.ble m n)) c.doms.length c
  | _, _ => false

def Stable (ss : List Stage) (v w : V) : Prop :=
  ∀ s ∈ ss, s.rank v ≠ 0 → s.rank w ≤ s.rank v

theorem stable {ss : List Stage} {ps c ρ v w} (sc : Cube.Sat c ρ) (free : Free ps ρ)
    (ok : ss.all (fun s => s.kept ps c v w) = true) : Stable ss (v.inst ρ) (w.inst ρ) := by
  intro s m pos
  have pass := List.all_eq_true.mp ok s m
  unfold Stage.kept at pass
  split at pass <;> try contradiction
  rename_i x y left right
  rcases Bool.or_eq_true_iff.mp pass with eq | check
  · rw [Stage.rank, Stage.rank, selected sc left, selected sc right, equal_sound sc eq]
    exact Nat.le_refl _
  obtain ⟨d,sd,h⟩ := verified sc check
  have eq := possible_ok sd free h
  cases a : s.atState d v <;> rw [a] at eq <;> try cases eq
  rename_i n
  rw [stage_sound sd a] at pos ⊢
  simp only [Sx.bind, beq_iff_eq, pos, ite_false] at eq
  cases z : s.atState d w <;> rw [z] at eq <;> try cases eq
  rw [stage_sound sd z]
  exact Nat.ble_eq.mp (Sx.ok.inj eq)

end F0.V11.QInd
