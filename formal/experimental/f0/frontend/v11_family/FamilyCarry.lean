import FamilyCells

/-!
# Preserving a predicate through unchanged operands

A write can settle a test on one element and leave the others undecided.
Use an input test only when Lean can transfer its truth to the output.
No correspondence between the two domains is assumed.
-/

namespace F0.V11.Family.Cells
open Sym

def ReadsBool (p : Prog) (ρ : Nat → V) (n : Nat) (env : List Sv) (e : Core) (b : Bool) : Prop :=
  eval p n (insts ρ env) e = .ok (.bool b)

def settled (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (e : Core) (b : Bool) : Bool :=
  match (sev p c n env e).bind (Sv.truth c) with
  | .ok a => a == b
  | _ => false

theorem settled_ok {p c n env e b ρ} (sat : c.Sat ρ) (h : settled p c n env e b = true) :
    ReadsBool p ρ n env e b := by
  unfold settled at h
  split at h <;> try cases h
  rename_i a z
  rw [eq_of_beq h] at z
  cases k : sev p c n env e with
  | ok s =>
    rw [k] at z
    unfold ReadsBool
    rw [insts_map, sev_ok sat k, truth_sound sat (s := s) z]
  | need | fault => rw [k] at z; cases z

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
    ReadsBool p ρ (n + 1) env (.all d body) true ↔ ∀ x ∈ xs, ReadsBool p ρ n (x :: env) body true := by
  have a := elements_agrees sat ((mirror (p := p) sat n).ev env d)
  change sElements c ((sinterp p c n).ev env d) = _ at h
  rw [h] at a
  change (elements (eval p n (insts ρ env) d)).bind
    (quant true fun v => eval p n (v :: insts ρ env) body) = .ok (.bool true) ↔ _
  rw [show elements (eval p n (insts ρ env) d) = .ok (insts ρ xs) from a]
  change quant true (fun v => eval p n (v :: insts ρ env) body) (insts ρ xs) = .ok (.bool true) ↔ _
  simp only [quant_iff, insts_map (xs := xs), List.forall_mem_map]
  rfl

/-- Given that a test returned the requested Boolean on the input,
prove that it returns the same Boolean on the output. -/
def transfer (p : Prog) (c : Cube) (n : Nat) (old new : List Sv) (next : Core → Bool → Bool)
    (e : Core) (b : Bool) : Bool :=
  settled p c n new e b || sameInput p c n old new e || next e b

theorem transfer_ok {p c n old new next ρ e b} (sat : c.Sat ρ)
    (ih : ∀ a z, next a z = true → ReadsBool p ρ n old a z → ReadsBool p ρ n new a z)
    (h : transfer p c n old new next e b = true) (pre : ReadsBool p ρ n old e b) :
    ReadsBool p ρ n new e b := by
  rcases Bool.or_eq_true_iff.mp h with direct | recur
  · rcases Bool.or_eq_true_iff.mp direct with known | same
    · exact settled_ok sat known
    · unfold ReadsBool at pre
      rw [sameInput_ok sat same] at pre
      exact pre
  · exact ih _ _ recur pre

/-- A branch can be ignored only if the guard or the result contradicts
a successful evaluation on that input path. -/
def path (p : Prog) (c : Cube) (n : Nat) (old new : List Sv) (next : Core → Bool → Bool)
    (g : Core) (side : Bool) (e : Core) (want : Bool) : Bool :=
  settled p c n old e (!want) || settled p c n old g (!side) ||
    (transfer p c n old new next g side && transfer p c n old new next e want)

theorem path_ok {p c n old new next ρ g side e want} (sat : c.Sat ρ)
    (ih : ∀ a z, next a z = true → ReadsBool p ρ n old a z → ReadsBool p ρ n new a z)
    (h : path p c n old new next g side e want = true)
    (guard : ReadsBool p ρ n old g side) (result : ReadsBool p ρ n old e want) :
    ReadsBool p ρ n new g side ∧ ReadsBool p ρ n new e want := by
  rcases Bool.or_eq_true_iff.mp h with impossible | both
  · rcases Bool.or_eq_true_iff.mp impossible with v | v
    · have bad := (settled_ok sat v).symm.trans result
      cases want <;> cases bad
    · have bad := (settled_ok sat v).symm.trans guard
      cases side <;> cases bad
  · have z := Bool.and_eq_true_iff.mp both
    exact ⟨transfer_ok sat ih z.1 guard, transfer_ok sat ih z.2 result⟩

theorem condition_iff {p ρ n env g a b want} :
    ReadsBool p ρ (n + 1) env (.ite g a b) want ↔
    (ReadsBool p ρ n env g true ∧ ReadsBool p ρ n env a want) ∨
    (ReadsBool p ρ n env g false ∧ ReadsBool p ρ n env b want) := by
  unfold ReadsBool
  change onBool (eval p n (insts ρ env) g) (fun _ => eval p n (insts ρ env) a)
    (fun _ => eval p n (insts ρ env) b) .fault .gap = .ok (.bool want) ↔ _
  cases eval p n (insts ρ env) g with
  | ok v =>
    cases v <;> simp [onBool]
    rename_i d
    cases d <;> simp
  | fault | gap => simp [onBool]

/-- Each output element needs either a direct proof or a successful
implication from a checked input element. -/
def carry (p : Prog) (c : Cube) : Nat → List Sv → List Sv → Core → Bool → Bool
  | n + 1, old, new, .op _ es, _ => es.all (sameInput p c n old new)
  | n + 1, old, new, .ite g a b, want =>
    path p c n old new (carry p c n old new) g true a want &&
      path p c n old new (carry p c n old new) g false b want
  | n + 1, old, new, .all d a, true =>
    match sElements c (sev p c n old d), sElements c (sev p c n new d) with
    | .ok xs, .ok ys => ys.all fun y =>
      settled p c n (y :: new) a true || xs.any fun x => carry p c n (x :: old) (y :: new) a true
    | _, _ => false
  | _, _, _, _, _ => false

theorem carry_ok {p : Prog} {c ρ} (sat : c.Sat ρ) :
    ∀ {n old new e want}, carry p c n old new e want = true →
      ReadsBool p ρ n old e want → ReadsBool p ρ n new e want := by
  intro n
  induction n with
  | zero => intro old new e want h; cases h
  | succ n ih =>
    intro old new e want h pre
    cases e <;> try cases h
    case op o es =>
      rw [carry] at h
      change (evals (eval p n (insts ρ old)) es).bind (apply o) = .ok (.bool want) at pre
      rw [inputs_ok sat h] at pre
      exact pre
    case ite g a b =>
      rw [carry, Bool.and_eq_true] at h
      rw [condition_iff] at pre ⊢
      rcases pre with ⟨q, z⟩ | ⟨q, z⟩
      · exact Or.inl (path_ok sat (fun _ _ => ih) h.1 q z)
      · exact Or.inr (path_ok sat (fun _ _ => ih) h.2 q z)
    case all d body =>
      cases want <;> try cases h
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
    | some e => carry p c (budget - 1) [s] [t] e true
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
