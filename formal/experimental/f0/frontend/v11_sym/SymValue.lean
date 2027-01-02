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
  /-- One of these cells holds `true`. -/
  | any (is : List Nat)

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
  /-- Whether cell `i` holds one of `vs`. Such a cell has no value of its own: it only names a question about
  another cell, so that a linear form can count the cells for which the answer is yes. -/
  | mark (i : Nat) (vs : List V)

structure Cube where
  doms : List Dom
  facts : List Atom

/-! ## Meaning -/

/-- What a value counts for in a linear form: an integer itself, and `true` one. -/
@[inline] def num : V → Int
  | .int z => z
  | .bool true => 1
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
  | .any is => is.any fun i => isYes (ρ i)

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

/-- The other cells matter only to a mark. -/
def Dom.Has (ρ : Nat → V) : Dom → V → Prop
  | .fin vs, v => v ∈ vs
  | .int, v => ∃ z, v = .int z
  | .any, _ => True
  | .mark i vs, v => v = .bool (mem (ρ i) vs)

/-- Every declared cell is in its domain, and every fact holds. -/
def Cube.Sat (c : Cube) (ρ : Nat → V) : Prop :=
  (∀ i d, nth c.doms i = some d → d.Has ρ (ρ i)) ∧ ∀ a ∈ c.facts, a.Holds ρ

/-! ## Well formed terms -/

def isInt : V → Bool
  | .int _ => true
  | _ => false

def Dom.ints : Dom → Bool
  | .fin vs => vs.all isInt
  | .int => true
  | .any | .mark .. => false

/-- The cell is declared and holds integers. -/
def Cube.int (c : Cube) (i : Nat) : Bool :=
  match nth c.doms i with
  | some d => d.ints
  | none => false

/-- The cell is declared, and something is known of it. -/
def Cube.read (c : Cube) (i : Nat) : Bool :=
  match nth c.doms i with
  | some .any | none => false
  | some _ => true

/-- A linear form reads such cells only. -/
def Cube.terms (c : Cube) : List (Int × Nat) → Bool
  | [] => true
  | (_, i) :: ts => c.read i && c.terms ts

/-- A mark asks about a declared cell. -/
def Dom.wf (c : Cube) : Dom → Bool
  | .mark i _ => (nth c.doms i).isSome
  | _ => true

def Cube.wf (c : Cube) : Bool := c.facts.all (fun a => c.terms a.ts) && c.doms.all (Dom.wf c)

def Bit.wf (c : Cube) : Bit → Bool
  | .lit _ => true
  | .cell i => (nth c.doms i).isSome
  | .any is => is.all fun i => (nth c.doms i).isSome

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
    | _ => cases h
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

theorem read_declared {c : Cube} {i} (h : c.read i = true) : (nth c.doms i).isSome = true := by
  unfold Cube.read at h
  split at h <;> simp_all

/-- Two assignments that agree on the declared cells. -/
def Same (c : Cube) (ρ ρ' : Nat → V) : Prop := ∀ i, (nth c.doms i).isSome = true → ρ' i = ρ i

theorem same_tsum {c : Cube} {ρ ρ'} (same : Same c ρ ρ') : ∀ {ts}, c.terms ts = true →
    tsum ρ' ts = tsum ρ ts
  | [], _ => rfl
  | (a, i) :: ts, h => by
    simp only [Cube.terms, Bool.and_eq_true] at h
    simp only [tsum, same i (read_declared h.1), same_tsum same h.2]

theorem same_bits {c : Cube} {ρ ρ'} (same : Same c ρ ρ') {gs : List Bit} (h : gs.all (Bit.wf c) = true) :
    gs.map (Bit.inst ρ') = gs.map (Bit.inst ρ) := by
  refine List.map_congr_left fun g m => ?_
  have w := List.all_eq_true.mp h g m
  cases g with
  | lit => rfl
  | cell i => simp only [Bit.inst, same i w]
  | any is =>
    simp only [Bit.inst]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun i => and_congr_right fun m => ?_
    rw [same i (List.all_eq_true.mp w i m)]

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

theorem extend_at {ρ : Nat → V} {n ws j x} (h : nth ws j = some x) : extend ρ n ws (n + j) = x := by
  have : ¬ n + j < n := by omega
  simp [extend, this, h]

/-- Each value is one of the values at its place, and there are as many of one as of the other. -/
inductive Fill : List Dom → List V → Prop where
  | nil : Fill [] []
  | int {ds z vs} : Fill ds vs → Fill (.int :: ds) (.int z :: vs)
  | any {ds v vs} : Fill ds vs → Fill (.any :: ds) (v :: vs)
  | cons {us ds v vs} : v ∈ us → Fill ds vs → Fill (.fin us :: ds) (v :: vs)

theorem Fill.nth {ds vs ρ} (h : Fill ds vs) : ∀ {i d}, F0.V11.nth ds i = some d →
    ∃ v, F0.V11.nth vs i = some v ∧ d.Has ρ v := by
  induction h with
  | nil => intro i d e; cases e
  | int _ ih =>
    intro i d e
    cases i with
    | zero => cases e; exact ⟨_, rfl, _, rfl⟩
    | succ i => exact ih e
  | any _ ih =>
    intro i d e
    cases i with
    | zero => cases e; exact ⟨_, rfl, trivial⟩
    | succ i => exact ih e
  | cons a _ ih =>
    intro i d e
    cases i with
    | zero => cases e; exact ⟨_, rfl, a⟩
    | succ i => exact ih e

/-- Old cells and facts keep their meaning when cells are added. -/
theorem sat_add {c : Cube} {ρ ds ws} (sat : c.Sat ρ) (wf : c.wf = true) (fill : Fill ds ws) :
    (c.add ds).Sat (extend ρ c.doms.length ws) := by
  simp only [Cube.wf, Bool.and_eq_true] at wf
  constructor
  · intro i d e
    simp only [Cube.add, nth_get] at e
    by_cases k : i < c.doms.length
    · rw [List.getElem?_append_left k, ← nth_get] at e
      have own := sat.1 i d e
      rw [show extend ρ c.doms.length ws i = ρ i by simp [extend, k]]
      cases d with
      | mark j vs =>
        have w := List.all_eq_true.mp wf.2 _ (List.mem_of_getElem? (nth_get.symm.trans e))
        simp only [Dom.Has] at own ⊢
        rw [own, same_extend j w]
      | _ => exact own
    · rw [List.getElem?_append_right (Nat.le_of_not_lt k), ← nth_get] at e
      obtain ⟨v, hv, m⟩ := fill.nth (ρ := extend ρ c.doms.length ws) e
      simpa only [extend, k, ite_false, hv, Option.getD_some] using m
  · intro a m
    have w := List.all_eq_true.mp wf.1 a m
    have h := sat.2 a m
    unfold Atom.Holds Atom.eval at *
    rwa [same_tsum same_extend w]

/-! ## Results that may need a decision -/

/-- What a proof would have to decide first. Only a hint: every decision that a certificate makes
is checked for itself. -/
inductive Want where
  | split (cell : Nat)
  | ask (a : Atom)
  /-- There is no mark that says whether cell `i` holds one of `vs`. -/
  | mark (i : Nat) (vs : List V)
  /-- There is no cell for the quotient of this form by `d`. -/
  | quot (d : Int) (a : Atom)
  /-- There is no rule. The proof fails here. -/
  | stuck

inductive Sx (α : Type) where
  | ok (a : α)
  | fault
  | need (w : Want)

/-- What the symbolic evaluator gives for an expression. -/
abbrev Sr := Sx Sv

@[inline] def Sx.bind {α β} (r : Sx α) (k : α → Sx β) : Sx β :=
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

/-- Whether cell `i` holds one of `vs`, if its domain says so. -/
def Cube.among (c : Cube) (i : Nat) (vs : List V) : Option Bool :=
  match nth c.doms i with
  | some (.fin us) =>
    if us.all (mem · vs) then some true else if us.all fun u => !mem u vs then some false else none
  | _ => none

theorem among_sound {c : Cube} {ρ i vs b} (sat : c.Sat ρ) (h : c.among i vs = some b) : mem (ρ i) vs = b := by
  unfold Cube.among at h
  split at h
  · rename_i us e
    have m := sat.1 i _ e
    split at h
    · rename_i all; cases h; exact List.all_eq_true.mp all _ m
    · split at h <;> cases h
      rename_i none_
      simpa using List.all_eq_true.mp none_ _ m
  · cases h

/-- The value of a cell whose domain has only one, or of a mark that is decided. -/
def Cube.value (c : Cube) (i : Nat) : Option V :=
  match nth c.doms i with
  | some (.fin [v]) => some v
  | some (.mark j vs) => match c.among j vs with
    | some b => some (.bool b)
    | none => none
  | _ => none

theorem value_sound {c : Cube} {ρ i v} (sat : c.Sat ρ) (h : c.value i = some v) : ρ i = v := by
  unfold Cube.value at h
  split at h
  · rename_i e
    cases h
    exact List.mem_singleton.mp (sat.1 i _ e)
  · rename_i e
    split at h <;> cases h
    rename_i k
    rw [← among_sound sat k]
    exact sat.1 i _ e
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
@[inline] def Sv.fields (c : Cube) (s : Sv) : Option (Nat × List Sv) :=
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

/-- Whether one of these cells holds `true`. One that does decides, wherever it is. -/
def Cube.someYes (c : Cube) : List Nat → Option Bool
  | [] => some false
  | i :: is => match c.value i with
    | some v => if isYes v then some true else c.someYes is
    | none => match c.someYes is with
      | some true => some true
      | _ => none

theorem someYes_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {is b}, c.someYes is = some b →
    (is.any fun i => isYes (ρ i)) = b
  | [], _, h => by cases h; rfl
  | i :: is, b, h => by
    unfold Cube.someYes at h
    rw [List.any_cons]
    split at h
    · rename_i v e
      rw [value_sound sat e]
      split at h
      · rename_i y; cases h; rw [y]; rfl
      · rename_i y; rw [Bool.eq_false_iff.mpr y, someYes_sound sat h]; rfl
    · split at h <;> cases h
      rename_i e
      rw [someYes_sound sat e, Bool.or_true]

def Bit.known (c : Cube) : Bit → Option Bool
  | .lit b => some b
  | .cell i => match c.value i with
    | some v => some (isYes v)
    | none => none
  | .any is => c.someYes is

theorem bit_known {c : Cube} {ρ b} (sat : c.Sat ρ) : ∀ {g : Bit}, g.known c = some b → g.inst ρ = b
  | .lit _, h => Option.some.inj h
  | .cell i, h => by
    simp only [Bit.known] at h
    cases e : c.value i with
    | none => rw [e] at h; cases h
    | some v => rw [e] at h; simp only [Bit.inst, value_sound sat e]; exact Option.some.inj h
  | .any _, h => someYes_sound sat h

/-- A decided bit as a literal. -/
def Bit.now (c : Cube) (g : Bit) : Bit :=
  match g.known c with
  | some b => .lit b
  | none => g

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

/-- Look up a membership bit in the suffix starting at its cell. Marks still
refer to the original cube, as do disjunctions of cells. -/
private def bitAt (c : Cube) (ds : List Dom) : Bit → Option Bool
  | .cell i => match nth ds 0 with
    | some (.fin [v]) => some (isYes v)
    | some (.mark ..) => Bit.known c (.cell i)
    | _ => none
  | g => g.known c

private def position (off : Nat) : Bit → Nat
  | .cell i => i
  | _ => off

private theorem bitAt_drop (c : Cube) (off : Nat) (g : Bit) :
    bitAt c (c.doms.drop (position off g)) g = g.known c := by
  cases g with
  | cell i =>
    simp only [position, bitAt, Bit.known, Cube.value, nth_get, List.getElem?_drop, Nat.add_zero]
    cases c.doms[i]? with
    | none => rfl
    | some d =>
      cases d with
      | fin vs => cases vs with
        | nil => rfl
        | cons _ vs => cases vs <;> rfl
      | _ => rfl
  | _ => rfl

private theorem drop_position (c : Cube) (off i : Nat) :
    (if off ≤ i then (c.doms.drop off).drop (i - off) else c.doms.drop i) = c.doms.drop i := by
  split
  · rw [List.drop_drop, show off + (i - off) = i by omega]
  · rfl

/-- A row of successive cells needs one traversal of the domains. Keep the
suffix at the last index so repeated indices also work. Restart for an
earlier cell, and stop as soon as membership is unknown. -/
private def pickedFrom (c : Cube) (off : Nat) (ds : List Dom) : List Bit → List Sv → Option (List Sv)
  | g :: gs, x :: xs => do
    let i := position off g
    let rest := if off ≤ i then ds.drop (i - off) else c.doms.drop i
    let b ← bitAt c rest g
    if b then return x :: (← pickedFrom c i rest gs xs)
    else pickedFrom c i rest gs xs
  | _, _ => some []

private theorem pickedFrom_drop (c : Cube) (off : Nat) (gs : List Bit) (xs : List Sv) :
    pickedFrom c off (c.doms.drop off) gs xs = picked c gs xs := by
  induction gs generalizing xs off with
  | nil => rfl
  | cons g gs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [pickedFrom, drop_position, bitAt_drop, ih, picked]
      cases g.known c with
      | none => rfl
      | some b => cases b <;> cases picked c gs xs <;> rfl

def pickedScan (c : Cube) := pickedFrom c 0 c.doms

@[csimp] theorem picked_scan : @picked = @pickedScan := by
  funext c gs xs
  exact (pickedFrom_drop c 0 gs xs).symm

/-- After an unknown membership, keep every guard and its element together.
Use the same domain suffix as `pickedFrom`, but continue past unknown bits. -/
private def guardedFrom (c : Cube) (off : Nat) (ds : List Dom) :
    List Bit → List Sv → List (Bit × Sv) → List (Bit × Sv)
  | g :: gs, x :: xs, acc =>
    let i := position off g
    let rest := if off ≤ i then ds.drop (i - off) else c.doms.drop i
    let b := match bitAt c rest g with
      | some b => Bit.lit b
      | none => g
    guardedFrom c i rest gs xs ((b, x) :: acc)
  | _, _, acc => acc.reverse

private theorem guardedFrom_eq (c : Cube) (gs : List Bit) (xs : List Sv) :
    ∀ off acc, guardedFrom c off (c.doms.drop off) gs xs acc =
      acc.reverse ++ (gs.map (Bit.now c)).zip xs := by
  induction gs generalizing xs with
  | nil => intro off acc; simp [guardedFrom]
  | cons g gs ih =>
    intro off acc
    cases xs with
    | nil => simp [guardedFrom]
    | cons x xs =>
      simp only [guardedFrom, drop_position, bitAt_drop, ih, List.map_cons, List.zip_cons_cons,
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, Bit.now]

/-- The flag says whether all guards are known. Drop false rows only
in that case. At the first unknown guard keep the entire remaining
list, continuing at this domain instead of starting over. -/
private def listedFrom (c : Cube) (off : Nat) (ds : List Dom) :
    List Bit → List Sv → Bool × List (Bit × Sv)
  | g :: gs, x :: xs =>
    let i := position off g
    let rest := if off ≤ i then ds.drop (i - off) else c.doms.drop i
    match bitAt c rest g with
    | none => (false, guardedFrom c i rest gs xs [(g, x)])
    | some b =>
      let (fixed, ys) := listedFrom c i rest gs xs
      if fixed && !b then (true, ys) else (fixed, (.lit b, x) :: ys)
  | _, _ => (true, [])

def listed (c : Cube) (gs : List Bit) (xs : List Sv) := (listedFrom c 0 c.doms gs xs).2

theorem listed_eq (c : Cube) (gs : List Bit) (xs : List Sv) :
    listed c gs xs = match picked c gs xs with
      | some ss => ss.map fun s => (Bit.lit true, s)
      | none => (gs.map (Bit.now c)).zip xs := by
  suffices ∀ off, listedFrom c off (c.doms.drop off) gs xs = (match picked c gs xs with
      | some ss => (true, ss.map fun s => (Bit.lit true, s))
      | none => (false, (gs.map (Bit.now c)).zip xs)) by
    unfold listed
    rw [show c.doms = c.doms.drop 0 from rfl, this]
    cases picked c gs xs <;> rfl
  induction gs generalizing xs with
  | nil => intro; rfl
  | cons g gs ih =>
    intro off
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [listedFrom, drop_position, bitAt_drop, ih, guardedFrom_eq, picked,
        List.map_cons, List.zip_cons_cons, Bit.now]
      cases g.known c with
      | none => rfl
      | some b => cases b <;> cases picked c gs xs <;> rfl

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
    | some v, some s => some (a * num v + s)
    | _, _ => none

theorem known_tsum {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {ts z}, c.known ts = some z → tsum ρ ts = z
  | [], _, h => by cases h; rfl
  | (a, i) :: ts, _, h => by
    unfold Cube.known at h
    split at h <;> cases h
    rename_i e k
    simp only [tsum, value_sound sat e, known_tsum sat k]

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
  | .pick gs xs => match knownPickFrom c 0 c.doms gs xs with
    | some vs => some (.list vs)
    | none => none
/-- As in `pickedFrom`, keep the suffix starting at the last cell. Here we
also need each selected value. Stop at the first unknown value, even if
all remaining membership bits are known. -/
private def knownPickFrom (c : Cube) (off : Nat) (ds : List Dom) : List Bit → List Sv → Option (List V)
  | g :: gs, x :: xs => do
    let i := position off g
    let rest := if off ≤ i then ds.drop (i - off) else c.doms.drop i
    let b ← bitAt c rest g
    if b then
      let v ← x.known c
      return v :: (← knownPickFrom c i rest gs xs)
    else knownPickFrom c i rest gs xs
  | _, _ => some []
def knowns (c : Cube) : List Sv → Option (List V)
  | [] => some []
  | s :: ss => match s.known c with
    | some v => match knowns c ss with
      | some vs => some (v :: vs)
      | none => none
    | none => none
end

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

private theorem knownPickFrom_drop (c : Cube) (off : Nat) (gs : List Bit) (xs : List Sv) :
    knownPickFrom c off (c.doms.drop off) gs xs = knownPick c gs xs := by
  induction gs generalizing xs off with
  | nil => cases xs <;> rfl
  | cons g gs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [knownPickFrom, drop_position, bitAt_drop, ih, knownPick]
      cases g.known c with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => cases x.known c <;> cases knownPick c gs xs <;> rfl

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
    rw [show knownPickFrom c 0 c.doms gs xs = knownPick c gs xs from knownPickFrom_drop c 0 gs xs] at e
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
    | some (.mark ..) => match c.value i with
      | none => some i
      | some _ => c.openTerm ts
    | _ => c.openTerm ts

def Bit.free (c : Cube) : Bit → Option Nat
  | .lit _ => none
  | .cell i => c.openTerm [(1, i)]
  | .any is => c.openTerm (is.map fun i => (1, i))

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

/-! ## Marks -/

/-- Equality of Booleans that the kernel reduces at once. -/
def beqBool : Bool → Bool → Bool
  | true, true | false, false => true
  | _, _ => false

theorem beqBool_iff {a b} : beqBool a b = true ↔ a = b := by cases a <;> cases b <;> simp [beqBool]

/-- The first of these domains, counted from `n`, that marks what `f` says of cell `i` on `us`. -/
def findMark (i : Nat) (us : List V) (f : V → Bool) : List Dom → Nat → Option Nat
  | [], _ => none
  | d :: ds, n => match d with
    | .mark j vs => if Nat.beq i j && us.all fun u => beqBool (mem u vs) (f u) then some n else
        findMark i us f ds (n + 1)
    | _ => findMark i us f ds (n + 1)

theorem findMark_sound {i us f} : ∀ {ds n k}, findMark i us f ds n = some k →
    ∃ vs, n ≤ k ∧ nth ds (k - n) = some (.mark i vs) ∧ ∀ u ∈ us, mem u vs = f u
  | [], _, _, h => by cases h
  | d :: ds, n, k, h => by
    have rest : findMark i us f ds (n + 1) = some k →
        ∃ vs, n ≤ k ∧ nth (d :: ds) (k - n) = some (.mark i vs) ∧ ∀ u ∈ us, mem u vs = f u := fun h => by
      obtain ⟨vs, le, at_, all⟩ := findMark_sound h
      refine ⟨vs, by omega, ?_, all⟩
      rw [show k - n = (k - (n + 1)) + 1 by omega]
      exact at_
    unfold findMark at h
    split at h
    · split at h
      · rename_i vs c
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true, beqBool_iff] at c
        cases Nat.eq_of_beq_eq_true c.1
        exact ⟨vs, Nat.le_refl _, by rw [Nat.sub_self]; rfl, c.2⟩
      · exact rest h
    · exact rest h

/-- The cell that says whether `f` holds of cell `i`. -/
def Cube.markFor (c : Cube) (i : Nat) (f : V → Bool) : Option Nat :=
  match nth c.doms i with
  | some (.fin us) => findMark i us f c.doms 0
  | _ => none

theorem markFor_sound {c : Cube} {ρ i f n} (sat : c.Sat ρ) (h : c.markFor i f = some n) :
    ρ n = .bool (f (ρ i)) := by
  unfold Cube.markFor at h
  split at h
  · rename_i us e
    obtain ⟨vs, _, at_, all⟩ := findMark_sound h
    rw [← all _ (sat.1 i _ e)]
    exact sat.1 n _ at_
  · cases h

/-- The first of these domains, counted from `n`, that marks just this list. `findMark` compares all the values of
the cell with each mark, which is a lot of work for the kernel. -/
def findList (i : Nat) (vs : List V) : List Dom → Nat → Option Nat
  | [], _ => none
  | d :: ds, n => match d with
    | .mark j ws => if Nat.beq i j && V.same (.list vs) (.list ws) then some n else findList i vs ds (n + 1)
    | _ => findList i vs ds (n + 1)

theorem findList_sound {i vs} : ∀ {ds n k}, findList i vs ds n = some k → n ≤ k ∧ nth ds (k - n) = some (.mark i vs)
  | [], _, _, h => by cases h
  | d :: ds, n, k, h => by
    have rest : findList i vs ds (n + 1) = some k → n ≤ k ∧ nth (d :: ds) (k - n) = some (.mark i vs) := fun h => by
      obtain ⟨le, at_⟩ := findList_sound h
      refine ⟨by omega, ?_⟩
      rw [show k - n = (k - (n + 1)) + 1 by omega]
      exact at_
    unfold findList at h
    split at h
    · split at h
      · rename_i c
        cases h
        simp only [Bool.and_eq_true] at c
        cases Nat.eq_of_beq_eq_true c.1
        cases same_iff.mp c.2
        exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
      · exact rest h
    · exact rest h

/-- The cell that says whether cell `i` holds one of `vs`. -/
def Cube.markOf (c : Cube) (i : Nat) (vs : List V) : Option Nat :=
  match findList i vs c.doms 0 with
  | some n => some n
  | none => c.markFor i (mem · vs)

theorem markOf_sound {c : Cube} {ρ i vs n} (sat : c.Sat ρ) (h : c.markOf i vs = some n) :
    ρ n = .bool (mem (ρ i) vs) := by
  unfold Cube.markOf at h
  split at h
  · rename_i e
    cases h
    exact sat.1 n _ (findList_sound e).2
  · exact markFor_sound sat h

/-- Whether cell `i` holds one of `vs`, as a term. -/
def Cube.member (c : Cube) (i : Nat) (vs : List V) : Option Sv :=
  match c.among i vs with
  | some b => some (.val (.bool b))
  | none => match c.markOf i vs with
    | some n => some (.cell n)
    | none => none

theorem member_sound {c : Cube} {ρ i vs s} (sat : c.Sat ρ) (h : c.member i vs = some s) :
    s.inst ρ = .bool (mem (ρ i) vs) := by
  unfold Cube.member at h
  split at h
  · rename_i e; cases h; rw [among_sound sat e]; rfl
  · split at h <;> cases h
    rename_i e
    exact markOf_sound sat e

/-! ## The cases of a cell -/

def Cube.narrow (c : Cube) (i : Nat) (vs : List V) : Cube := { c with doms := c.doms.set i (.fin vs) }
def Cube.fix (c : Cube) (i : Nat) (v : V) : Cube := c.narrow i [v]

/-- What a cell can hold, each value with what the cube then is. A mark has two cases, which part the values
of the cell that it asks about. -/
def Cube.casesOf (c : Cube) (i : Nat) : Option (List (V × Cube)) :=
  match nth c.doms i with
  | some (.fin vs) => some (vs.map fun v => (v, c.fix i v))
  | some (.mark j vs) => match nth c.doms j with
    | some (.fin us) => some [(.bool true, c.narrow j (us.filter (mem · vs))),
        (.bool false, c.narrow j (us.filter fun u => !mem u vs))]
    | _ => none
  | _ => none

theorem sat_narrow {c : Cube} {ρ i vs} (sat : c.Sat ρ) (h : ρ i ∈ vs) : (c.narrow i vs).Sat ρ := by
  refine ⟨fun j d e => ?_, sat.2⟩
  simp only [Cube.narrow, nth_get, List.getElem?_set] at e
  split at e
  · rename_i ij
    split at e <;> cases e
    subst ij
    exact h
  · exact sat.1 j d (by rw [nth_get]; exact e)

theorem sat_fix {c : Cube} {ρ i} (sat : c.Sat ρ) : (c.fix i (ρ i)).Sat ρ :=
  sat_narrow sat (List.mem_singleton.mpr rfl)

/-- One of the cases has the value of the cell. -/
theorem casesOf_has {c : Cube} {ρ i ds} (sat : c.Sat ρ) (h : c.casesOf i = some ds) : ∃ d, (ρ i, d) ∈ ds := by
  unfold Cube.casesOf at h
  split at h
  · rename_i vs e
    cases h
    exact ⟨_, List.mem_map_of_mem (f := fun v => (v, c.fix i v)) (sat.1 i _ e)⟩
  · rename_i j vs e
    split at h <;> cases h
    rw [show ρ i = _ from sat.1 i _ e]
    cases mem (ρ j) vs
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_self⟩
  · cases h

/-- Such a case allows the assignment. -/
theorem casesOf_sat {c : Cube} {ρ i ds d} (sat : c.Sat ρ) (h : c.casesOf i = some ds) (m : (ρ i, d) ∈ ds) :
    d.Sat ρ := by
  unfold Cube.casesOf at h
  split at h
  · cases h
    obtain ⟨v, _, e⟩ := List.mem_map.mp m
    injection e with e e'
    rw [← e', e]
    exact sat_fix sat
  · rename_i j vs e
    split at h <;> cases h
    rename_i us k
    have own : ρ i = .bool (mem (ρ j) vs) := sat.1 i _ e
    have has := sat.1 j _ k
    rw [own] at m
    rcases List.mem_cons.mp m with m | m
    · injection m with a b
      injection a with a
      rw [b]
      exact sat_narrow sat (List.mem_filter.mpr ⟨has, a⟩)
    · injection List.mem_singleton.mp m with a b
      injection a with a
      rw [b]
      exact sat_narrow sat (List.mem_filter.mpr ⟨has, by rw [a]; rfl⟩)
  · cases h

end F0.V11.Sym
