import FamilyCells

/-!
# Preserving a predicate through unchanged operands

A write can settle a test on one element and leave the others undecided.
Use an input test only when Lean can transfer its truth to the output.
No correspondence between the two domains is assumed.
-/

namespace F0.V11.Family.Cells
open Sym

def Stands (p : Prog) (ρ : Nat → V) (n : Nat) (env : List Sv) (e : Core) : Prop :=
  eval p n (insts ρ env) e = .ok (.bool true)

def settled (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (e : Core) : Bool :=
  (sev p c n env e).bind (Sv.truth c) matches .ok true

theorem settled_ok {p c n env e ρ} (sat : c.Sat ρ) (h : settled p c n env e = true) :
    Stands p ρ n env e := by
  unfold settled at h
  cases k : sev p c n env e with
  | ok s =>
    rw [k] at h
    have z : Sv.truth c s = .ok true := by
      change (Sv.truth c s matches .ok true) = true at h
      split at h <;> first | assumption | cases h
    unfold Stands
    rw [insts_map, sev_ok sat k, truth_sound sat z]
  | need | fault => rw [k] at h; cases h

def sameInput (p : Prog) (c : Cube) (n : Nat) (old new : List Sv) (e : Core) : Bool :=
  match sev p c n old e, sev p c n new e with
  | .ok x, .ok y => (c.same sameDepth x y matches .ok true)
  | _, _ => false

theorem sameInput_ok {p c n old new e ρ} (sat : c.Sat ρ)
    (h : sameInput p c n old new e = true) :
    eval p n (insts ρ old) e = eval p n (insts ρ new) e := by
  unfold sameInput at h
  split at h <;> try cases h
  rename_i x y a b
  have t := same_tells (n := sameDepth) (a := x) (b := y) sat
  split at h <;> try cases h
  rename_i eq
  rw [eq] at t
  rw [insts_map, insts_map, sev_ok sat a, sev_ok sat b, (show x.inst ρ = y.inst ρ from t.mp rfl)]

theorem inputs_ok {p c n old new ρ} (sat : c.Sat ρ) :
    ∀ {es}, es.all (sameInput p c n old new) = true →
      evals (eval p n (insts ρ old)) es = evals (eval p n (insts ρ new)) es
  | [], _ => rfl
  | e :: es, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [evals, evals, sameInput_ok sat h.1, inputs_ok sat h.2]

theorem quant_iff {f : V → SourceSem.Res V} : ∀ {xs}, quant true f xs = .ok (.bool true) ↔
    ∀ x ∈ xs, f x = .ok (.bool true)
  | [] => by simp [quant]
  | x :: xs => by
    by_cases h : f x = .ok (.bool true)
    · rw [quant_go h, quant_iff]
      simp [h]
    · rw [quant_stop h]
      have ne : stopped (f x) ≠ .ok (.bool true) := by
        generalize f x = r at h ⊢
        cases r with
        | ok v => cases v <;> first | exact h | intro a; cases a
        | fault | gap => intro a; cases a
      simp [ne, h]

theorem all_stands {p c n env d body xs ρ} (sat : c.Sat ρ)
    (h : sElements c (sev p c n env d) = .ok xs) :
    Stands p ρ (n + 1) env (.all d body) ↔ ∀ x ∈ xs, Stands p ρ n (x :: env) body := by
  have a := elements_agrees sat ((mirror (p := p) sat n).ev env d)
  change sElements c ((sinterp p c n).ev env d) = _ at h
  rw [h] at a
  change (elements (eval p n (insts ρ env) d)).bind
    (quant true fun v => eval p n (v :: insts ρ env) body) = .ok (.bool true) ↔ _
  rw [show elements (eval p n (insts ρ env) d) = .ok (insts ρ xs) from a]
  change quant true (fun v => eval p n (v :: insts ρ env) body) (insts ρ xs) = .ok (.bool true) ↔ _
  simp only [quant_iff, insts_map (xs := xs), List.forall_mem_map]
  rfl

/-- Each output element needs either a direct proof or a successful
implication from a checked input element. -/
def carry (p : Prog) (c : Cube) : Nat → List Sv → List Sv → Core → Bool
  | n + 1, old, new, .op _ es => es.all (sameInput p c n old new)
  | n + 1, old, new, .all d a =>
    match sElements c (sev p c n old d), sElements c (sev p c n new d) with
    | .ok xs, .ok ys => ys.all fun y =>
      settled p c n (y :: new) a || xs.any fun x => carry p c n (x :: old) (y :: new) a
    | _, _ => false
  | _, _, _, _ => false

theorem carry_ok {p : Prog} {c ρ} (sat : c.Sat ρ) :
    ∀ {n old new e}, carry p c n old new e = true →
      Stands p ρ n old e → Stands p ρ n new e := by
  intro n
  induction n with
  | zero => intro old new e h; cases h
  | succ n ih =>
    intro old new e h pre
    cases e <;> try cases h
    case op o es =>
      rw [carry] at h
      change (evals (eval p n (insts ρ old)) es).bind (apply o) = .ok (.bool true) at pre
      rw [inputs_ok sat h] at pre
      exact pre
    case all d body =>
      rw [carry] at h
      split at h <;> try cases h
      rename_i xs ys a b
      have before := (all_stands sat a).mp pre
      apply (all_stands sat b).mpr
      intro y m
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h y m) with direct | same
      · exact settled_ok sat direct
      · obtain ⟨x, i, t⟩ := List.any_eq_true.mp same
        exact ih t (before _ i)

def carries (p : Prog) (c : Cube) (s t : Sv) (is : List Nat) : Bool :=
  is.all fun i => match nth p.funcs i with
    | some e => carry p c (budget - 1) [s] [t] e
    | none => false

theorem carries_ok {p c s t is ρ} (sat : c.Sat ρ) (h : carries p c s t is = true)
    (pre : nice p is (s.inst ρ) = true) : nice p is (t.inst ρ) = true := by
  apply List.all_eq_true.mpr
  intro i m
  have a := List.all_eq_true.mp h i m
  have b := List.all_eq_true.mp pre i m
  split at a <;> try cases a
  rename_i e k
  have old : eval p budget [] (.call i [.lit (s.inst ρ)]) = .ok (.bool true) := by
    split at b <;> first | assumption | cases b
  rw [enter k] at old
  have new : eval p (budget - 1) [t.inst ρ] e = .ok (.bool true) := carry_ok sat a old
  rw [enter k, new]

end F0.V11.Family.Cells
