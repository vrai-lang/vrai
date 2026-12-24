import V11Core

/-!
# Partly known values

A state under a symbolic proof is a fixed skeleton with unknown cells. `Sv` is such a value. A
`Cube` says what is known of the cells: a domain for each, and linear facts over those that hold
integers. `Sv.inst` gives the value for one assignment `ρ`, and `Cube.Sat` says which assignments
a cube allows. One index is one value, so two uses of a cell are always equal.

`Sx` is a result that may still need a decision. `Agrees` relates it to what the canonical
evaluator gives. An undecided result claims nothing.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

/-- Whether an element of a `pick` is there: decided, or the Boolean in a cell. -/
inductive Bit where
  | lit (b : Bool)
  | cell (i : Nat)

/-- A value with unknown parts. `lin k ts` is the integer `k + Σ a · cell i` over `(a, i)` in `ts`.
`pick gs xs` is the list of those `xs` whose bit is set: a set over known elements, or a sequence of
bounded length. -/
inductive Sv where
  | val (v : V)
  | cell (i : Nat)
  | con (tag : Nat) (args : List Sv)
  | list (xs : List Sv)
  | lin (k : Int) (ts : List (Int × Nat))
  | pick (gs : List Bit) (xs : List Sv)

instance : Inhabited Sv := ⟨.val default⟩

/-- The linear form `k + Σ a · cell i`. As a fact it says that the form is at most 0. -/
structure Atom where
  k : Int
  ts : List (Int × Nat)

inductive Dom where
  | fin (vs : List V)
  /-- Some integer. -/
  | int
  /-- Nothing is known. Reading such a cell is `stuck`. -/
  | any

structure Cube where
  doms : List Dom
  facts : List Atom

/-! ## Meaning -/

/-- The integer in a value. `Cube.int` keeps every other kind of value out of linear forms. -/
def num : V → Int
  | .int z => z
  | _ => 0

def tsum (ρ : Nat → V) : List (Int × Nat) → Int
  | [] => 0
  | (a, i) :: ts => a * num (ρ i) + tsum ρ ts

def Atom.eval (ρ : Nat → V) (a : Atom) : Int := a.k + tsum ρ a.ts
def Atom.Holds (ρ : Nat → V) (a : Atom) : Prop := a.eval ρ ≤ 0

def isYes : V → Bool
  | .bool b => b
  | _ => false

def Bit.inst (ρ : Nat → V) : Bit → Bool
  | .lit b => b
  | .cell i => isYes (ρ i)

/-- The elements whose bit is set, in order. -/
def pickOf {α} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: pickOf bs xs else pickOf bs xs
  | _, _ => []

mutual
def Sv.inst (ρ : Nat → V) : Sv → V
  | .val v => v
  | .cell i => ρ i
  | .con t as => .con t (insts ρ as)
  | .list xs => .list (insts ρ xs)
  | .lin k ts => .int (k + tsum ρ ts)
  | .pick gs xs => .list (pickOf (gs.map (Bit.inst ρ)) (insts ρ xs))
def insts (ρ : Nat → V) : List Sv → List V
  | [] => []
  | s :: ss => s.inst ρ :: insts ρ ss
end

theorem insts_map {ρ} : ∀ {xs}, insts ρ xs = xs.map (Sv.inst ρ)
  | [] => rfl
  | _ :: xs => by rw [insts, insts_map (xs := xs)]; rfl

def Dom.Has : Dom → V → Prop
  | .fin vs, v => v ∈ vs
  | .int, v => ∃ z, v = .int z
  | .any, _ => True

/-- Every declared cell is in its domain, and every fact holds. -/
def Cube.Sat (c : Cube) (ρ : Nat → V) : Prop :=
  (∀ i d, nth c.doms i = some d → d.Has (ρ i)) ∧ ∀ a ∈ c.facts, a.Holds ρ

/-! ## Well formed terms -/

def isInt : V → Bool
  | .int _ => true
  | _ => false

def Dom.ints : Dom → Bool
  | .fin vs => vs.all isInt
  | .int => true
  | .any => false

/-- The cell is declared and holds integers. -/
def Cube.int (c : Cube) (i : Nat) : Bool :=
  match nth c.doms i with
  | some d => d.ints
  | none => false

/-- Every cell of a linear form holds an integer. -/
def Cube.terms (c : Cube) : List (Int × Nat) → Bool
  | [] => true
  | (_, i) :: ts => c.int i && c.terms ts

def Cube.wf (c : Cube) : Bool := c.facts.all fun a => c.terms a.ts

def Bit.wf (c : Cube) : Bit → Bool
  | .lit _ => true
  | .cell i => (nth c.doms i).isSome

mutual
def Sv.wf (c : Cube) : Sv → Bool
  | .val _ => true
  | .cell i => (nth c.doms i).isSome
  | .con _ as => wfs c as
  | .list xs => wfs c xs
  | .lin _ ts => c.terms ts
  | .pick gs xs => gs.all (Bit.wf c) && wfs c xs
def wfs (c : Cube) : List Sv → Bool
  | [] => true
  | s :: ss => s.wf c && wfs c ss
end

theorem nth_get {α} : ∀ {xs : List α} {i}, nth xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp only [nth, List.getElem?_cons_succ, nth_get (xs := xs)]

theorem nth_map {α β} {f : α → β} {xs : List α} {i} : nth (xs.map f) i = (nth xs i).map f := by
  simp [nth_get]

theorem int_cell {c : Cube} {ρ i} (sat : c.Sat ρ) (h : c.int i = true) : ρ i = .int (num (ρ i)) := by
  unfold Cube.int at h
  split at h
  · rename_i d e
    have m := sat.1 i d e
    cases d with
    | fin vs =>
      have := List.all_eq_true.mp h _ m
      cases k : ρ i <;> simp_all [isInt, num]
    | int => obtain ⟨z, e⟩ := m; simp [e, num]
    | any => cases h
  · cases h

/-! ### New cells -/

/-- `ρ` with the cells from `n` on taken from `ws`. -/
def extend (ρ : Nat → V) (n : Nat) (ws : List V) : Nat → V := fun i =>
  if i < n then ρ i else (nth ws (i - n)).getD (ρ i)

/-- New cells take the indices after the declared ones. -/
def Cube.add (c : Cube) (ds : List Dom) : Cube := { c with doms := c.doms ++ ds }

theorem below {c : Cube} {i} (h : (nth c.doms i).isSome = true) : i < c.doms.length := by
  rw [nth_get] at h
  by_cases k : i < c.doms.length
  · exact k
  · simp [k] at h

theorem int_declared {c : Cube} {i} (h : c.int i = true) : (nth c.doms i).isSome = true := by
  unfold Cube.int at h
  split at h <;> simp_all

/-- Two assignments that agree on the declared cells. -/
def Same (c : Cube) (ρ ρ' : Nat → V) : Prop := ∀ i, (nth c.doms i).isSome = true → ρ' i = ρ i

theorem same_tsum {c : Cube} {ρ ρ'} (same : Same c ρ ρ') : ∀ {ts}, c.terms ts = true →
    tsum ρ' ts = tsum ρ ts
  | [], _ => rfl
  | (a, i) :: ts, h => by
    simp only [Cube.terms, Bool.and_eq_true] at h
    simp only [tsum, same i (int_declared h.1), same_tsum same h.2]

theorem same_bits {c : Cube} {ρ ρ'} (same : Same c ρ ρ') {gs : List Bit} (h : gs.all (Bit.wf c) = true) :
    gs.map (Bit.inst ρ') = gs.map (Bit.inst ρ) := by
  refine List.map_congr_left fun g m => ?_
  have w := List.all_eq_true.mp h g m
  cases g with
  | lit => rfl
  | cell i => simp only [Bit.inst, same i w]

mutual
theorem same_inst {c : Cube} {ρ ρ'} (same : Same c ρ ρ') : ∀ {s : Sv}, s.wf c = true →
    s.inst ρ' = s.inst ρ
  | .val _, _ => rfl
  | .cell i, h => same i h
  | .con _ as, h => by simp only [Sv.inst, same_insts same (ss := as) h]
  | .list xs, h => by simp only [Sv.inst, same_insts same (ss := xs) h]
  | .lin _ ts, h => by simp only [Sv.inst, same_tsum same (ts := ts) h]
  | .pick gs xs, h => by
    simp only [Sv.wf, Bool.and_eq_true] at h
    simp only [Sv.inst, same_bits same h.1, same_insts same (ss := xs) h.2]
theorem same_insts {c : Cube} {ρ ρ'} (same : Same c ρ ρ') : ∀ {ss : List Sv}, wfs c ss = true →
    insts ρ' ss = insts ρ ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [wfs, Bool.and_eq_true] at h
    simp only [insts, same_inst same h.1, same_insts same h.2]
end

theorem same_extend {c : Cube} {ρ ws} : Same c ρ (extend ρ c.doms.length ws) := fun i h => by
  simp [extend, below h]

/-- Each value is in the domain at its place, and there are as many of one as of the other. -/
inductive Fill : List Dom → List V → Prop where
  | nil : Fill [] []
  | cons {d ds v vs} : d.Has v → Fill ds vs → Fill (d :: ds) (v :: vs)

theorem Fill.nth {ds vs} (h : Fill ds vs) : ∀ {i d}, F0.V11.nth ds i = some d →
    ∃ v, F0.V11.nth vs i = some v ∧ d.Has v := by
  induction h with
  | nil => intro i d e; cases e
  | cons a _ ih =>
    intro i d e
    cases i with
    | zero => cases e; exact ⟨_, rfl, a⟩
    | succ i => exact ih e

/-- Old cells and facts keep their meaning when cells are added. -/
theorem sat_add {c : Cube} {ρ ds ws} (sat : c.Sat ρ) (wf : c.wf = true) (fill : Fill ds ws) :
    (c.add ds).Sat (extend ρ c.doms.length ws) := by
  constructor
  · intro i d e
    simp only [Cube.add, nth_get] at e
    by_cases k : i < c.doms.length
    · rw [List.getElem?_append_left k, ← nth_get] at e
      simp only [extend, k, ite_true]
      exact sat.1 i d e
    · rw [List.getElem?_append_right (Nat.le_of_not_lt k), ← nth_get] at e
      obtain ⟨v, hv, m⟩ := fill.nth e
      simpa only [extend, k, ite_false, hv, Option.getD_some] using m
  · intro a m
    have w := List.all_eq_true.mp wf a m
    have h := sat.2 a m
    unfold Atom.Holds Atom.eval at *
    rwa [same_tsum same_extend w]

/-! ## Results that may need a decision -/

/-- What a proof would have to decide first. Only a hint: every decision that a certificate makes
is checked for itself. -/
inductive Want where
  | split (cell : Nat)
  | ask (a : Atom)
  /-- There is no rule. The proof fails here. -/
  | stuck

inductive Sx (α : Type) where
  | ok (a : α)
  | fault
  | need (w : Want)

/-- What the symbolic evaluator gives for an expression. -/
abbrev Sr := Sx Sv

def Sx.bind {α β} (r : Sx α) (k : α → Sx β) : Sx β :=
  match r with
  | .ok a => k a
  | .fault => .fault
  | .need w => .need w

/-- A decided result is the result of the canonical evaluator, with `f` for the meaning of a
symbolic value. An undecided one says nothing. -/
def Agrees {α β} (f : α → β) (r : Res β) : Sx α → Prop
  | .ok a => r = .ok (f a)
  | .fault => r = .fault
  | .need _ => True

theorem Agrees.bind {α β α' β'} {f : α → β} {g : α' → β'} {r : Res β} {s : Sx α}
    {k : β → Res β'} {k' : α → Sx α'} (h : Agrees f r s)
    (hk : ∀ a, Agrees g (k (f a)) (k' a)) : Agrees g (r.bind k) (s.bind k') := by
  cases s with
  | ok a => rw [show r = _ from h]; exact hk a
  | fault => rw [show r = _ from h]; exact rfl
  | need => trivial

/-- A canonical result as a symbolic one. A gap is `stuck`. -/
def lift {α} : Res α → Sx α
  | .ok a => .ok a
  | .fault => .fault
  | .gap _ => .need .stuck

theorem lift_agrees {α β} {f : α → β} {r : Res α} {r' : Res β}
    (h : r' = r.bind fun a => .ok (f a)) : Agrees f r' (lift r) := by
  subst h
  cases r <;> first | rfl | trivial

/-! ## Views -/

/-- The value of a cell whose domain has only one. -/
def Cube.value (c : Cube) (i : Nat) : Option V :=
  match nth c.doms i with
  | some (.fin [v]) => some v
  | _ => none

theorem value_sound {c : Cube} {ρ i v} (sat : c.Sat ρ) (h : c.value i = some v) : ρ i = v := by
  unfold Cube.value at h
  split at h
  · rename_i e
    cases h
    exact List.mem_singleton.mp (sat.1 i _ e)
  · cases h

/-- A cell with one value is that value. -/
def Sv.head (c : Cube) : Sv → Sv
  | .cell i => match c.value i with
    | some v => .val v
    | none => .cell i
  | s => s

theorem head_inst {c : Cube} {ρ s} (sat : c.Sat ρ) : (Sv.head c s).inst ρ = s.inst ρ := by
  cases s with
  | cell i =>
    simp only [Sv.head]
    split
    · rename_i e; simp only [Sv.inst, value_sound sat e]
    · rfl
  | _ => rfl

theorem insts_val {ρ} : ∀ {vs : List V}, insts ρ (vs.map .val) = vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, insts, Sv.inst, insts_val (vs := vs)]

/-- The constructor and its arguments, if they are known. -/
def Sv.fields (c : Cube) (s : Sv) : Option (Nat × List Sv) :=
  match s.head c with
  | .con t as => some (t, as)
  | .val (.con t vs) => some (t, vs.map .val)
  | _ => none

theorem fields_sound {c : Cube} {ρ s t as} (sat : c.Sat ρ) (h : Sv.fields c s = some (t, as)) :
    s.inst ρ = .con t (insts ρ as) := by
  rw [← head_inst sat]
  unfold Sv.fields at h
  split at h <;> cases h
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e, insts_val]; rfl

def Bit.known (c : Cube) : Bit → Option Bool
  | .lit b => some b
  | .cell i => match c.value i with
    | some v => some (isYes v)
    | none => none

theorem bit_known {c : Cube} {ρ b} (sat : c.Sat ρ) : ∀ {g : Bit}, g.known c = some b → g.inst ρ = b
  | .lit _, h => Option.some.inj h
  | .cell i, h => by
    simp only [Bit.known] at h
    cases e : c.value i with
    | none => rw [e] at h; cases h
    | some v => rw [e] at h; simp only [Bit.inst, value_sound sat e]; exact Option.some.inj h

/-- The elements that are there, if every bit is known. -/
def picked (c : Cube) : List Bit → List Sv → Option (List Sv)
  | g :: gs, x :: xs => match g.known c, picked c gs xs with
    | some b, some ss => some (if b then x :: ss else ss)
    | _, _ => none
  | _, _ => some []

theorem picked_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {gs xs ss}, picked c gs xs = some ss →
    pickOf (gs.map (Bit.inst ρ)) (insts ρ xs) = insts ρ ss
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h; rfl
  | g :: gs, x :: xs, _, h => by
    unfold picked at h
    split at h <;> cases h
    rename_i b ss e k
    simp only [List.map_cons, insts, pickOf, bit_known sat e, picked_sound sat k]
    cases b <;> rfl

/-- The elements of a list whose length is known. -/
def Sv.elems (c : Cube) (s : Sv) : Option (List Sv) :=
  match s.head c with
  | .list xs => some xs
  | .val (.list vs) => some (vs.map .val)
  | .pick gs xs => picked c gs xs
  | _ => none

theorem elems_sound {c : Cube} {ρ s xs} (sat : c.Sat ρ) (h : Sv.elems c s = some xs) :
    s.inst ρ = .list (insts ρ xs) := by
  rw [← head_inst sat]
  unfold Sv.elems at h
  split at h
  · rename_i e; cases h; rw [e]; rfl
  · rename_i e; cases h; rw [e, insts_val]; rfl
  · rename_i e; rw [e, Sv.inst, picked_sound sat h]
  · cases h

def Cube.known (c : Cube) : List (Int × Nat) → Option Int
  | [] => some 0
  | (a, i) :: ts => match c.value i, c.known ts with
    | some (.int z), some s => some (a * z + s)
    | _, _ => none

theorem known_tsum {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {ts z}, c.known ts = some z → tsum ρ ts = z
  | [], _, h => by cases h; rfl
  | (a, i) :: ts, _, h => by
    unfold Cube.known at h
    split at h <;> cases h
    rename_i e k
    simp only [tsum, value_sound sat e, num, known_tsum sat k]

mutual
/-- The value of a term in which nothing is unknown. -/
def Sv.known (c : Cube) : Sv → Option V
  | .val v => some v
  | .cell i => c.value i
  | .con t as => match knowns c as with
    | some vs => some (.con t vs)
    | none => none
  | .list xs => match knowns c xs with
    | some vs => some (.list vs)
    | none => none
  | .lin k ts => match c.known ts with
    | some z => some (.int (k + z))
    | none => none
  | .pick gs xs => match knownPick c gs xs with
    | some vs => some (.list vs)
    | none => none
/-- An element that is not there need not be known. -/
def knownPick (c : Cube) : List Bit → List Sv → Option (List V)
  | _, [] => some []
  | [], _ :: _ => some []
  | g :: gs, x :: xs => match g.known c with
    | some true => match x.known c, knownPick c gs xs with
      | some v, some vs => some (v :: vs)
      | _, _ => none
    | some false => knownPick c gs xs
    | none => none
def knowns (c : Cube) : List Sv → Option (List V)
  | [] => some []
  | s :: ss => match s.known c with
    | some v => match knowns c ss with
      | some vs => some (v :: vs)
      | none => none
    | none => none
end

mutual
theorem known_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {s : Sv} {v}, s.known c = some v →
    s.inst ρ = v
  | .val _, _, h => by cases h; rfl
  | .cell _, _, h => value_sound sat h
  | .con _ as, _, h => by
    unfold Sv.known at h
    split at h <;> cases h
    rename_i e
    simp only [Sv.inst, knowns_sound sat (ss := as) e]
  | .list xs, _, h => by
    unfold Sv.known at h
    split at h <;> cases h
    rename_i e
    simp only [Sv.inst, knowns_sound sat (ss := xs) e]
  | .lin _ _, _, h => by
    unfold Sv.known at h
    split at h <;> cases h
    rename_i e
    simp only [Sv.inst, known_tsum sat e]
  | .pick gs xs, _, h => by
    unfold Sv.known at h
    split at h <;> cases h
    rename_i e
    simp only [Sv.inst, knownPick_sound sat (xs := xs) e]
theorem knownPick_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {gs : List Bit} {xs : List Sv} {vs},
    knownPick c gs xs = some vs → pickOf (gs.map (Bit.inst ρ)) (insts ρ xs) = vs
  | gs, [], _, h => by
    unfold knownPick at h
    cases h
    cases gs <;> rfl
  | [], _ :: _, _, h => by unfold knownPick at h; cases h; rfl
  | g :: gs, x :: xs, _, h => by
    unfold knownPick at h
    split at h
    · rename_i e
      split at h <;> cases h
      rename_i k k'
      simp only [List.map_cons, insts, pickOf, bit_known sat e, known_sound sat k, knownPick_sound sat k', ite_true]
    · rename_i e
      simp only [List.map_cons, insts, pickOf, bit_known sat e, Bool.false_eq_true, ite_false]
      exact knownPick_sound sat h
    · cases h
theorem knowns_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {ss : List Sv} {vs},
    knowns c ss = some vs → insts ρ ss = vs
  | [], _, h => by cases h; rfl
  | s :: ss, _, h => by
    unfold knowns at h
    split at h <;> try contradiction
    rename_i e
    split at h <;> cases h
    rename_i e'
    simp only [insts, known_sound sat e, knowns_sound sat e']
end

/-! ### What to decide next -/

def Cube.openTerm (c : Cube) : List (Int × Nat) → Option Nat
  | [] => none
  | (_, i) :: ts => match nth c.doms i with
    | some (.fin (_ :: _ :: _)) => some i
    | _ => c.openTerm ts

def Bit.free (c : Cube) : Bit → Option Nat
  | .lit _ => none
  | .cell i => c.openTerm [(1, i)]

mutual
/-- The first cell with several known values. -/
def Sv.free (c : Cube) : Sv → Option Nat
  | .val _ => none
  | .cell i => c.openTerm [(1, i)]
  | .con _ as => frees c as
  | .list xs => frees c xs
  | .lin _ ts => c.openTerm ts
  | .pick gs xs => match gs.findSome? (Bit.free c) with
    | some i => some i
    | none => freePick c gs xs
/-- Of the elements only those that are there matter. -/
def freePick (c : Cube) : List Bit → List Sv → Option Nat
  | _, [] => none
  | [], _ :: _ => none
  | g :: gs, x :: xs => match g.known c with
    | some false => freePick c gs xs
    | _ => match x.free c with
      | some i => some i
      | none => freePick c gs xs
def frees (c : Cube) : List Sv → Option Nat
  | [] => none
  | s :: ss => match s.free c with
    | some i => some i
    | none => frees c ss
end

def undecided {α} (c : Cube) (ss : List Sv) : Sx α :=
  match frees c ss with
  | some i => .need (.split i)
  | none => .need .stuck

theorem undecided_agrees {α β} {f : α → β} {r c ss} : Agrees f r (undecided c ss) := by
  unfold undecided
  split <;> trivial

end F0.V11.Sym
