import FamilyKind

/-!
# Formulas: what an expression says about a state that is not known

The state is a variable `v` of a known kind, and the number of atoms `N` is a variable too. A formula says two things only: that
a cell of `v` is, or is not, one of some constructors, and that two names are, or are not, the same atom. A cell is a field of
`v`, or a field that is a map, read at a name. A name stands for an atom that is not known. `all` and `ex` stay as they are.

`go` finds the formula of an expression. It goes from the outside to the inside with a stack of what is still to be read of the
value (`El`), so it reads a map after an update, or a map made for all atoms, only at a name. Locals are
closures (`Cl`). `go_sound` says that the formula is what the evaluator gives.

Names are numbers. A binder at depth `d` binds the name `d`.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

structure Cell where
  path : List Nat
  key : Option Nat

inductive Form where
  | tt | ff
  | mem (c : Cell) (ts : List Nat)
  | non (c : Cell) (ts : List Nat)
  | same (i j : Nat)
  | diff (i j : Nat)
  | and (a b : Form)
  | or (a b : Form)
  | all (a : Form)
  | ex (a : Form)

/-! ## What a formula means -/

def has (t : Nat) : List Nat → Bool
  | [] => false
  | u :: us => Nat.beq t u || has t us

/-- The number of a constructor. For a Boolean, 1 is true. -/
def tag : V → Nat
  | .bool true => 1
  | .con t _ => t
  | _ => 0

/-- The value of a cell. It is a value of its own if the state has no such cell. -/
def follow : List Nat → V → V
  | [], v => v
  | i :: p, v => match v with
    | .con _ vs => match nth vs i with
      | some w => follow p w
      | none => .bool false
    | _ => .bool false

def Cell.val (ν : Nat → Nat) (v : V) (c : Cell) : V := match c.key with
  | none => follow c.path v
  | some k => match follow c.path v with
    | .list xs => (find (atomV (ν k)) xs).getD (.bool false)
    | _ => .bool false

/-- The names with one more, `d`. -/
def bind (ν : Nat → Nat) (d i : Nat) (k : Nat) : Nat := if k = d then i else ν k

def holds (N : Nat) (v : V) : Nat → (Nat → Nat) → Form → Prop
  | _, _, .tt => True
  | _, _, .ff => False
  | _, ν, .mem c ts => has (tag (c.val ν v)) ts = true
  | _, ν, .non c ts => has (tag (c.val ν v)) ts = false
  | _, ν, .same i j => ν i = ν j
  | _, ν, .diff i j => ν i ≠ ν j
  | d, ν, .and a b => holds N v d ν a ∧ holds N v d ν b
  | d, ν, .or a b => holds N v d ν a ∨ holds N v d ν b
  | d, ν, .all a => ∀ i, i < N → holds N v (d + 1) (bind ν d i) a
  | d, ν, .ex a => ∃ i, i < N ∧ holds N v (d + 1) (bind ν d i) a

def Cell.under (d : Nat) (c : Cell) : Bool := match c.key with
  | none => true
  | some k => Nat.blt k d

/-- It has no name but the first `d` and those that it binds. -/
def Form.under : Nat → Form → Bool
  | _, .tt | _, .ff => true
  | d, .mem c _ | d, .non c _ => c.under d
  | d, .same i j | d, .diff i j => Nat.blt i d && Nat.blt j d
  | d, .and a b | d, .or a b => a.under d && b.under d
  | d, .all a | d, .ex a => a.under (d + 1)

theorem val_agree {d : Nat} {ν μ : Nat → Nat} {v : V} {c : Cell} (h : ∀ k, k < d → ν k = μ k) (b : c.under d = true) :
    c.val ν v = c.val μ v := by
  obtain ⟨p, k⟩ := c
  cases k with
  | none => rfl
  | some k =>
    unfold Cell.val
    simp only [h k (Nat.blt_eq.mp b)]

theorem holds_agree {N v} : ∀ {f : Form} {d ν μ}, f.under d = true → (∀ k, k < d → ν k = μ k) → (holds N v d ν f ↔ holds N v d μ f)
  | .tt, _, _, _, _, _ | .ff, _, _, _, _, _ => Iff.rfl
  | .mem c _, _, _, _, b, h | .non c _, _, _, _, b, h => by simp only [holds, val_agree h b]
  | .same i j, _, _, _, b, h | .diff i j, _, _, _, b, h => by
    have b := Bool.and_eq_true_iff.mp b
    simp only [holds, h i (Nat.blt_eq.mp b.1), h j (Nat.blt_eq.mp b.2)]
  | .and _ _, _, _, _, b, h | .or _ _, _, _, _, b, h => by
    have b := Bool.and_eq_true_iff.mp b
    simp only [holds, holds_agree b.1 h, holds_agree b.2 h]
  | .all a, d, ν, μ, b, h | .ex a, d, ν, μ, b, h => by
    have : ∀ i, holds N v (d + 1) (bind ν d i) a ↔ holds N v (d + 1) (bind μ d i) a := fun i =>
      holds_agree b fun k l => by
        unfold bind
        split
        · rfl
        · exact h k (by omega)
    simp only [holds, this]

/-! ## Finding the formula -/

/-- A local: the state, a name, or an expression with the locals it is read in. -/
inductive Cl where
  | state
  | name (k : Nat)
  | clo (Γ : List Cl) (e : Core) (k : Kd)

/-- What is still to be read of a value. -/
inductive El where
  | proj (i : Nat)
  | get (k : Nat)

def Cl.kd (S : Kd) : Cl → Kd
  | .state => S
  | .name _ => .name
  | .clo _ _ k => k

def nameOf : Nat → List Cl → Core → Option Nat
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .var i => match nth Γ i with
      | some (.name k) => some k
      | some (.clo Δ e _) => nameOf n Δ e
      | _ => none
    | _ => none

/-- The constructor that an expression always is. -/
def constOf : Nat → List Cl → Core → Option Nat
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .lit (.bool b) => some (tag (.bool b))
    | .lit (.con t []) | .con t [] => some t
    | .var i => match nth Γ i with
      | some (.clo Δ e _) => constOf n Δ e
      | _ => none
    | _ => none

def tags : List V → Option (List Nat)
  | [] => some []
  | .con t [] :: vs => (tags vs).map (t :: ·)
  | _ => none

def cellOf (path : List Nat) : List El → Option Cell
  | [] => some ⟨path, none⟩
  | [.get k] => some ⟨path, some k⟩
  | .proj i :: st => cellOf (path ++ [i]) st
  | _ => none

def mkAnd : Form → Form → Form
  | .tt, b => b
  | .ff, _ => .ff
  | a, .tt => a
  | _, .ff => .ff
  | a, b => .and a b

def mkOr : Form → Form → Form
  | .ff, b => b
  | .tt, _ => .tt
  | a, .ff => a
  | _, .tt => .tt
  | a, b => .or a b

def both (f : Form → Form → Form) : Option Form → Option Form → Option Form
  | some a, some b => some (f a b)
  | _, _ => none

/-- `if c then a else b`, where `no` is the negation of `c`. -/
def cond (c no a b : Option Form) : Option Form := both mkOr (both mkAnd c a) (both mkAnd no b)

/-- For a Boolean: that its number is in `ts`, if `pos`, or that it is not. -/
def pick (ts : List Nat) (pos : Bool) (yes no : Option Form) : Option Form :=
  match has 1 ts == pos, has 0 ts == pos with
  | true, true => some .tt
  | true, false => yes
  | false, true => no
  | false, false => some .ff

/-- That two expressions are equal, if `pos`, or that they are not. Two cells are not compared with each other. -/
def equal (kind : Core → Option Kd) (name const : Core → Option Nat) (f : Core → List Nat → Bool → Option Form) (a b : Core) (pos : Bool) :
    Option Form := match kind a, kind b with
  | some .name, some .name => match name a, name b with
    | some i, some j => some (if Nat.beq i j then (if pos then .tt else .ff) else if pos then .same i j else .diff i j)
    | _, _ => none
  | some (.enum _), some (.enum _) => match const b, const a with
    | some t, _ => f a [t] pos
    | none, some t => f b [t] pos
    | none, none => none
  | some .bool, some .bool => cond (f a [1] true) (f a [1] false) (f b [1] pos) (f b [1] !pos)
  | _, _ => none

section
variable (fs : List Core) (S : Kd)

def closures (kind : Core → Option Kd) (Γ : List Cl) : List Core → Option (List Cl)
  | [] => some []
  | e :: es => match kind e, closures kind Γ es with
    | some k, some cs => some (.clo Γ e k :: cs)
    | _, _ => none

/-- That the constructor of what the stack reads of `e` is in `ts`, if `pos`, or that it is not. `d` is the number of names. -/
def go : Nat → Nat → List Cl → Core → List El → List Nat → Bool → Option Form
  | 0, _, _, _, _, _, _ => none
  | n + 1, d, Γ, e, st, ts, pos => match e with
    | .var i => match nth Γ i with
      | some .state => (cellOf [] st).map fun c => if pos then .mem c ts else .non c ts
      | some (.clo Δ e _) => go n d Δ e st ts pos
      | _ => none
    | .lit w => match st, constOf 1 Γ (.lit w) with
      | [], some t => some (if has t ts == pos then .tt else .ff)
      | _, _ => none
    | .con t es => match st, es with
      | [], [] => some (if has t ts == pos then .tt else .ff)
      | .proj i :: st, es => match nth es i with
        | some e => go n d Γ e st ts pos
        | none => none
      | _, _ => none
    | .ite c a b => cond (go n d Γ c [] [1] true) (go n d Γ c [] [1] false) (go n d Γ a st ts pos) (go n d Γ b st ts pos)
    | .let_ a b => match kd fs n (Γ.map (Cl.kd S)) a with
      | some k => go n d (.clo Γ a k :: Γ) b st ts pos
      | none => none
    | .call f es => match closures (kd fs n (Γ.map (Cl.kd S))) Γ es, nth fs f with
      | some cs, some b => go n d cs.reverse b st ts pos
      | _, _ => none
    | .all everyAtom b => match st with
      | [] => pick ts pos ((go n (d + 1) (.name d :: Γ) b [] [1] true).map .all) ((go n (d + 1) (.name d :: Γ) b [] [1] false).map .ex)
      | _ => none
    | .exists_ everyAtom b => match st with
      | [] => pick ts pos ((go n (d + 1) (.name d :: Γ) b [] [1] true).map .ex) ((go n (d + 1) (.name d :: Γ) b [] [1] false).map .all)
      | _ => none
    | .op o es => match o, es, st with
      | .proj i, [a], st => go n d Γ a (.proj i :: st) ts pos
      | .get, [m, a], st => match nameOf n Γ a with
        | some j => go n d Γ m (.get j :: st) ts pos
        | none => none
      | .put, [m, a, x], .get j :: st => match nameOf n Γ a, kd fs n (Γ.map (Cl.kd S)) m with
        | some i, some (.map _) => if Nat.beq i j then go n d Γ x st ts pos else
          cond (some (.same i j)) (some (.diff i j)) (go n d Γ x st ts pos) (go n d Γ m (.get j :: st) ts pos)
        | _, _ => none
      | .toMap, [.collect everyAtom (.list [.con 0 [.var 0, b]])], .get j :: st =>
        if Nat.blt j d then go n d (.name j :: Γ) b st ts pos else none
      | .not, [a], [] => pick ts pos (go n d Γ a [] [1] false) (go n d Γ a [] [1] true)
      | .eq, [a, b], [] => pick ts pos
        (equal (kd fs n (Γ.map (Cl.kd S))) (nameOf n Γ) (constOf n Γ) (fun e => go n d Γ e []) a b true)
        (equal (kd fs n (Γ.map (Cl.kd S))) (nameOf n Γ) (constOf n Γ) (fun e => go n d Γ e []) a b false)
      | .ne, [a, b], [] => pick ts pos
        (equal (kd fs n (Γ.map (Cl.kd S))) (nameOf n Γ) (constOf n Γ) (fun e => go n d Γ e []) a b false)
        (equal (kd fs n (Γ.map (Cl.kd S))) (nameOf n Γ) (constOf n Γ) (fun e => go n d Γ e []) a b true)
      | .mem, [a, .lit (.list vs)], [] => match kd fs n (Γ.map (Cl.kd S)) a, tags vs with
        | some (.enum _), some us => pick ts pos (go n d Γ a [] us true) (go n d Γ a [] us false)
        | _, _ => none
      | _, _, _ => none
    | _ => none
end

/-! ## It is sound -/

section
variable (p : Prog) (N : Nat) (S : Kd) (v : V)

mutual
/-- What a local can be, with `d` names. -/
def Den (d : Nat) (ν : Nat → Nat) : Cl → V → Prop
  | .state, x => x = v
  | .name k, x => k < d ∧ x = atomV (ν k)
  | .clo Γ e K, x => ∃ k env, Dens d ν Γ env ∧ eval p k env (fill N e) = .ok x ∧ Is N K x
def Dens (d : Nat) (ν : Nat → Nat) : List Cl → List V → Prop
  | [], env => env = []
  | c :: Γ, env => ∃ x xs, env = x :: xs ∧ Den d ν c x ∧ Dens d ν Γ xs
end
end

section
variable {p : Prog} {N : Nat} {S : Kd} {v : V}

mutual
theorem den_agree {d d' ν μ} (h : ∀ k, k < d → ν k = μ k) (le : d ≤ d') : ∀ {c : Cl} {x}, Den p N v d ν c x → Den p N v d' μ c x
  | .state, _, e => e
  | .name k, _, ⟨l, e⟩ => ⟨by omega, by rw [e, h k l]⟩
  | .clo Γ _ _, _, ⟨k, env, r, e⟩ => ⟨k, env, dens_agree h le (Γ := Γ) r, e⟩
theorem dens_agree {d d' ν μ} (h : ∀ k, k < d → ν k = μ k) (le : d ≤ d') : ∀ {Γ : List Cl} {env}, Dens p N v d ν Γ env → Dens p N v d' μ Γ env
  | [], _, e => e
  | c :: Γ, _, ⟨x, xs, e, a, b⟩ => ⟨x, xs, e, den_agree h le (c := c) a, dens_agree h le (Γ := Γ) b⟩
end

theorem dens_nth {d ν} : ∀ {Γ : List Cl} {env i c}, Dens p N v d ν Γ env → nth Γ i = some c → ∃ x, nth env i = some x ∧ Den p N v d ν c x
  | [], _, _, _, _, e => by cases e
  | _ :: _, _, 0, _, h, e => by
    obtain ⟨x, xs, rfl, a, _⟩ := h
    cases e
    exact ⟨x, rfl, a⟩
  | _ :: Γ, _, i + 1, _, h, e => by
    obtain ⟨x, xs, rfl, _, h⟩ := h
    exact dens_nth (Γ := Γ) (i := i) h e

theorem dens_append {d ν} : ∀ {Γ Δ : List Cl} {xs ys}, Dens p N v d ν Γ xs → Dens p N v d ν Δ ys → Dens p N v d ν (Γ ++ Δ) (xs ++ ys)
  | [], _, _, _, h, k => by cases h; exact k
  | _ :: Γ, _, _, _, h, k => by
    obtain ⟨x, xs, rfl, i, h⟩ := h
    exact ⟨x, _, rfl, i, dens_append (Γ := Γ) h k⟩

theorem dens_reverse {d ν} : ∀ {Γ : List Cl} {xs}, Dens p N v d ν Γ xs → Dens p N v d ν Γ.reverse xs.reverse
  | [], _, h => by cases h; rfl
  | c :: Γ, _, h => by
    obtain ⟨x, xs, rfl, i, h⟩ := h
    simp only [List.reverse_cons]
    exact dens_append (dens_reverse (Γ := Γ) h) ⟨x, [], rfl, i, rfl⟩

theorem dens_kd {d ν} (s : Is N S v) (b : ∀ k, ν k < N) : ∀ {Γ : List Cl} {env}, Dens p N v d ν Γ env → IsAll N (Γ.map (Cl.kd S)) env
  | [], _, h => h
  | c :: Γ, _, ⟨x, xs, e, a, h⟩ => ⟨x, xs, e, by
      cases c with
      | state => cases a; exact s
      | name k => exact ⟨_, b k, a.2⟩
      | clo => obtain ⟨_, _, _, _, i⟩ := a; exact i, dens_kd s b (Γ := Γ) h⟩

/-- `y` is what the stack reads of `x`. -/
def Reads (ν : Nat → Nat) : List El → V → V → Prop
  | [], x, y => x = y
  | .proj i :: st, x, y => ∃ t vs z, x = .con t vs ∧ nth vs i = some z ∧ Reads ν st z y
  | .get k :: st, x, y => ∃ xs z, x = .list xs ∧ find (atomV (ν k)) xs = some z ∧ Reads ν st z y

theorem follow_append {i} : ∀ {path : List Nat} {v t vs z}, follow path v = .con t vs → nth vs i = some z → follow (path ++ [i]) v = z
  | [], v, _, _, _, h, e => by
    change v = _ at h
    subst h
    simp only [List.nil_append, follow, e]
  | j :: path, v, _, _, _, h, e => by
    cases v with
    | con t ws =>
      simp only [follow, List.cons_append] at h ⊢
      cases k : nth ws j with
      | some w => rw [k] at h; exact follow_append (path := path) h e
      | none => rw [k] at h; cases h
    | _ => cases h

theorem cellOf_val {ν} {v : V} : ∀ {st path c x y}, cellOf path st = some c → follow path v = x → Reads ν st x y → c.val ν v = y
  | [], path, c, x, y, h, f, r => by cases h; cases r; exact f
  | [.get k], path, c, x, y, h, f, r => by
    cases h
    obtain ⟨xs, z, rfl, e, r⟩ := r
    cases r
    simp only [Cell.val, f, e, Option.getD]
  | .proj i :: st, path, c, x, y, h, f, r => by
    unfold cellOf at h
    obtain ⟨t, vs, z, rfl, e, r⟩ := r
    exact cellOf_val (st := st) h (follow_append f e) r
  | .get _ :: _ :: _, _, _, _, _, h, _, _ => by cases h

theorem mkAnd_iff {N v d ν} {a b : Form} : holds N v d ν (mkAnd a b) ↔ holds N v d ν a ∧ holds N v d ν b := by
  unfold mkAnd
  split <;> simp [holds]

theorem mkOr_iff {N v d ν} {a b : Form} : holds N v d ν (mkOr a b) ↔ holds N v d ν a ∨ holds N v d ν b := by
  unfold mkOr
  split <;> simp [holds]

theorem both_some {f : Form → Form → Form} {a b φ} (h : both f a b = some φ) : ∃ x y, a = some x ∧ b = some y ∧ φ = f x y := by
  unfold both at h
  split at h <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- `φ` says `Q`. -/
def Says (N : Nat) (v : V) (d : Nat) (ν : Nat → Nat) (o : Option Form) (Q : Prop) : Prop := ∀ φ, o = some φ → (Q ↔ holds N v d ν φ)

theorem cond_says {N v d ν c no a b} {Q R : Prop} (hc : Says N v d ν c Q) (hn : Says N v d ν no ¬Q) (ha : Q → Says N v d ν a R)
    (hb : ¬Q → Says N v d ν b R) : Says N v d ν (cond c no a b) R := by
  intro φ h
  obtain ⟨x, y, h1, h2, rfl⟩ := both_some h
  obtain ⟨c', a', rfl, rfl, rfl⟩ := both_some h1
  obtain ⟨n', b', rfl, rfl, rfl⟩ := both_some h2
  rw [mkOr_iff, mkAnd_iff, mkAnd_iff, ← hc _ rfl, ← hn _ rfl]
  by_cases q : Q
  · rw [ha q _ rfl]; simp [q]
  · rw [hb q _ rfl]; simp [q]

theorem has_one {b : Bool} : has (tag (.bool b)) [1] = b := by cases b <;> rfl

theorem pick_says {N v d ν ts pos yes no} {b : Bool} (hy : Says N v d ν yes (b = true)) (hn : Says N v d ν no (b = false)) :
    Says N v d ν (pick ts pos yes no) (has (tag (.bool b)) ts = pos) := by
  intro φ h
  unfold pick at h
  have t : has (tag (.bool b)) ts = if b then has 1 ts else has 0 ts := by cases b <;> rfl
  rw [t]
  split at h
  · rename_i e1 e2
    cases h
    cases b <;> simp_all [holds]
  · rename_i e1 e2
    rw [← hy _ h]
    cases b <;> simp_all
  · rename_i e1 e2
    rw [← hn _ h]
    cases b <;> simp_all
  · rename_i e1 e2
    cases h
    cases b <;> simp_all [holds]

theorem bind_ok {α β} {r : Res α} {f : α → Res β} {y} (h : r.bind f = .ok y) : ∃ a, r = .ok a ∧ f a = .ok y := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | _ => cases h

theorem evals_ok {f : Core → Res V} {e es ws} (h : evals f (e :: es) = .ok ws) : ∃ w vs, f e = .ok w ∧ evals f es = .ok vs ∧ ws = w :: vs := by
  rw [evals_cons] at h
  obtain ⟨w, e1, h⟩ := bind_ok h
  obtain ⟨vs, e2, h⟩ := bind_ok h
  cases h
  exact ⟨w, vs, e1, e2, rfl⟩

theorem quant_ok {b : Bool} {f : V → Res V} {N x} (h : quant b f (atoms N) = .ok x) :
    (x = .bool b ∧ ∀ i, i < N → f (atomV i) = .ok (.bool b)) ∨ (x = .bool !b ∧ ∃ i, i < N ∧ f (atomV i) = .ok (.bool !b)) := by
  rw [atoms_range] at h
  rcases quant_atoms (b := b) (f := f) N 0 with ⟨e, all⟩ | ⟨i, _, l, _, no, e⟩
  · rw [e] at h
    cases h
    exact .inl ⟨rfl, fun i l => all i (by omega) (by omega)⟩
  · rw [e] at h
    have l : i < N := by omega
    cases r : f (atomV i) with
    | ok w =>
      rw [r] at h no
      cases w with
      | bool c =>
        cases h
        have : c = !b := by cases b <;> cases c <;> first | rfl | exact absurd rfl no
        subst this
        exact .inr ⟨rfl, i, l, r⟩
      | _ => cases h
    | fault => rw [r] at h; cases h
    | gap => rw [r] at h; cases h

theorem nameOf_sound {d ν} : ∀ {n} {Γ : List Cl} {e j}, nameOf n Γ e = some j → ∀ {k env x}, Dens p N v d ν Γ env →
    eval p k env (fill N e) = .ok x → j < d ∧ x = atomV (ν j)
  | 0, _, _, _, h, _, _, _, _, _ => by cases h
  | n + 1, Γ, e, j, h, k, env, x, D, E => by
    unfold nameOf at h
    split at h <;> try cases h
    rename_i i
    cases k with
    | zero => cases E
    | succ k =>
    split at h <;> try cases h
    all_goals
      rename_i e1
      obtain ⟨y, e2, den⟩ := dens_nth D e1
      simp only [fill, evalAt, evalStep, evLocal, e2] at E
      cases E
    · exact den
    · obtain ⟨k, env, D, E, _⟩ := den
      exact nameOf_sound h D E

theorem constOf_sound {d ν} : ∀ {n} {Γ : List Cl} {e t}, constOf n Γ e = some t → ∀ {k env x}, Dens p N v d ν Γ env →
    eval p k env (fill N e) = .ok x → tag x = t
  | 0, _, _, _, h, _, _, _, _, _ => by cases h
  | n + 1, Γ, e, t, h, k, env, x, D, E => by
    cases k with
    | zero => cases E
    | succ k =>
    unfold constOf at h
    split at h <;> try cases h
    · cases E; rfl
    · cases E; rfl
    · cases E; rfl
    · split at h <;> try cases h
      rename_i e1
      obtain ⟨y, e2, den⟩ := dens_nth D e1
      simp only [fill, evalAt, evalStep, evLocal, e2] at E
      cases E
      obtain ⟨k, env, D, E, _⟩ := den
      exact constOf_sound h D E

theorem tags_mem {u} : ∀ {vs us}, tags vs = some us → (mem (.con u []) vs = has u us)
  | [], _, h => by cases h; rfl
  | w :: vs, us, h => by
    unfold tags at h
    split at h
    · rename_i e; cases e
    · rename_i t _ e
      cases e
      obtain ⟨us, h', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := tags_mem (u := u) h'
      rw [Bool.eq_iff_iff, mem_iff] at ih ⊢
      simp only [List.mem_cons, V.con.injEq, and_true, has, Bool.or_eq_true, Nat.beq_eq, ih]
    · cases h

variable {fs : List Core}

theorem closures_sound (T : p.funcs = fills N fs) {n d ν k env} {Γ : List Cl} (s : Is N S v) (b : ∀ k, ν k < N) (D : Dens p N v d ν Γ env) :
    ∀ {es cs vs}, closures (kd fs n (Γ.map (Cl.kd S))) Γ es = some cs → evals (eval p k env) (fills N es) = .ok vs → Dens p N v d ν cs vs
  | [], _, _, h, E => by cases h; cases E; rfl
  | e :: es, _, _, h, E => by
    unfold closures at h
    split at h <;> cases h
    rename_i e1 e2
    obtain ⟨w, ws, E1, E2, rfl⟩ := evals_ok E
    have i := kd_sound T n e1 k env (dens_kd s b D)
    rw [E1] at i
    exact ⟨w, ws, rfl, ⟨k, env, D, E1, i⟩, closures_sound T s b D e2 E2⟩

/-- The formula is what the evaluator gives. -/
structure Good (p : Prog) (N : Nat) (S : Kd) (fs : List Core) (v : V) (n : Nat) : Prop where
  says : ∀ {d Γ e st ts pos ν k env x y}, (∀ k, ν k < N) →
    Dens p N v d ν Γ env → eval p k env (fill N e) = .ok x → Reads ν st x y →
    Says N v d ν (go fs S n d Γ e st ts pos) (has (tag y) ts = pos)

theorem equal_says (T : p.funcs = fills N fs) (s : Is N S v) {n} (ih : Good p N S fs v n) {d Γ ν k env a b pos x y} (B : ∀ k, ν k < N)
    (D : Dens p N v d ν Γ env) (Ea : eval p k env (fill N a) = .ok x) (Eb : eval p k env (fill N b) = .ok y) :
    Says N v d ν (equal (kd fs n (Γ.map (Cl.kd S))) (nameOf n Γ) (constOf n Γ) (fun e => go fs S n d Γ e []) a b pos) (x.same y = pos) := by
  intro φ h
  have K := dens_kd s B D
  have swap : x.same y = y.same x := by rw [Bool.eq_iff_iff, same_iff, same_iff]; exact eq_comm
  have enum : ∀ {c t : Nat} {z}, Is N (.enum c) z → V.same z (.con t []) = has (tag z) [t] := by
    rintro c t _ ⟨u, _, rfl⟩
    rw [Bool.eq_iff_iff, same_iff]
    simp [has, tag]
  have con : ∀ {c t : Nat} {z}, Is N (.enum c) z → tag z = t → z = .con t [] := by
    rintro c t _ ⟨u, _, rfl⟩ rfl
    rfl
  unfold equal at h
  split at h
  · split at h <;> cases h
    rename_i i j e1 e2
    obtain ⟨_, rfl⟩ := nameOf_sound e1 D Ea
    obtain ⟨_, rfl⟩ := nameOf_sound e2 D Eb
    have : (atomV (ν i)).same (atomV (ν j)) = true ↔ ν i = ν j := by rw [same_iff, atomV_inj]
    split
    · rename_i c
      cases Nat.beq_eq.mp c
      have := this.mpr rfl
      cases pos <;> simp [holds, this]
    · cases pos <;> simp [holds, this, ← Bool.not_eq_true]
  · rename_i k1 k2
    have ia := kd_sound T n k1 k env K
    have ib := kd_sound T n k2 k env K
    rw [Ea] at ia
    rw [Eb] at ib
    cases e1 : constOf n Γ b with
    | some t =>
      rw [e1] at h
      cases con ib (constOf_sound e1 D Eb)
      rw [enum ia]
      exact ih.says (st := []) B D Ea rfl φ h
    | none =>
      rw [e1] at h
      cases e2 : constOf n Γ a with
      | some t =>
        rw [e2] at h
        cases con ia (constOf_sound e2 D Ea)
        rw [swap, enum ib]
        exact ih.says (st := []) B D Eb rfl φ h
      | none => rw [e2] at h; cases h
  · rename_i k1 k2
    have ia := kd_sound T n k1 k env K
    have ib := kd_sound T n k2 k env K
    rw [Ea] at ia
    rw [Eb] at ib
    obtain ⟨a', rfl⟩ := ia
    obtain ⟨b', rfl⟩ := ib
    have ha : ∀ pos, Says N v d ν (go fs S n d Γ a [] [1] pos) (a' = pos) := fun pos => by
      have := ih.says (st := []) (ts := [1]) (pos := pos) B D Ea rfl
      rwa [has_one] at this
    have hb : ∀ pos, Says N v d ν (go fs S n d Γ b [] [1] pos) (b' = pos) := fun pos => by
      have := ih.says (st := []) (ts := [1]) (pos := pos) B D Eb rfl
      rwa [has_one] at this
    have sm : (V.bool a').same (.bool b') = (a' == b') := by
      rw [Bool.eq_iff_iff, same_iff]; simp
    rw [sm]
    refine cond_says (Q := a' = true) (ha true) ?_ (fun q => ?_) (fun q => ?_) φ h
    · have := ha false; simpa using this
    · subst q; have := hb pos; cases b' <;> cases pos <;> simpa using this
    · have q : a' = false := by simpa using q
      subst q; have := hb (!pos); cases b' <;> cases pos <;> simpa using this
  · cases h

theorem const_says {N v d ν t ts} {pos : Bool} : Says N v d ν (some (if has t ts == pos then .tt else .ff)) (has t ts = pos) := by
  intro φ h
  cases h
  split
  · rename_i c; simp only [holds, iff_true]; exact eq_of_beq c
  · rename_i c; simp only [holds, iff_false]; exact fun e => c (by rw [e]; exact beq_self_eq_true _)

theorem evals_nth {f : Core → Res V} {N} : ∀ {es : List Core} {vs i e}, evals f (fills N es) = .ok vs → nth es i = some e →
    ∃ z, nth vs i = some z ∧ f (fill N e) = .ok z
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, i, _, E, h => by
    obtain ⟨w, ws, E1, E2, rfl⟩ := evals_ok E
    cases i with
    | zero => cases h; exact ⟨w, rfl, E1⟩
    | succ i => exact evals_nth (i := i) E2 h

theorem onBool_ok {r : Res V} {yes no : Unit → Res V} {x} (h : onBool r yes no .fault .gap = .ok x) :
    ∃ b, r = .ok (.bool b) ∧ (if b then yes () else no ()) = .ok x := by
  cases r with
  | ok v =>
    cases v with
    | bool b => cases b <;> exact ⟨_, rfl, h⟩
    | _ => cases h
  | _ => cases h

theorem one_ok {f : Core → Res V} {a ws} (h : evals f [a] = .ok ws) : ∃ w, f a = .ok w ∧ ws = [w] := by
  obtain ⟨w, vs, e, h', rfl⟩ := evals_ok h
  cases h'
  exact ⟨w, e, rfl⟩

theorem two_ok {f : Core → Res V} {a b ws} (h : evals f [a, b] = .ok ws) : ∃ w u, f a = .ok w ∧ f b = .ok u ∧ ws = [w, u] := by
  obtain ⟨w, vs, e, h', rfl⟩ := evals_ok h
  obtain ⟨u, e', rfl⟩ := one_ok h'
  exact ⟨w, u, e, e', rfl⟩

/-- A map made for all atoms, read at one of them. -/
theorem made_at {p : Prog} {N k env body x i xs z} (l : i < N)
    (h : eval p k env (.op .toMap [.collect (.lit (.list (atoms N))) (.list [.con 0 [.var 0, body]])]) = .ok x)
    (e : x = .list xs) (f : find (atomV i) xs = some z) : ∃ j, eval p j (atomV i :: env) body = .ok z := by
  have short : k < 4 ∨ ∃ j, k = j + 4 := by
    rcases Nat.lt_or_ge k 4 with h | h
    · exact .inl h
    · exact .inr ⟨k - 4, by omega⟩
  rcases short with short | ⟨j, rfl⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [atoms_range, List.range'_succ] at h
    rcases this with rfl | rfl | rfl | rfl <;> cases h
  · rcases made_map (p := p) (N := N) (k := j) (env := env) (body := body) with ⟨g, all, e'⟩ | ⟨_, none⟩
    · rw [e'] at h
      cases h
      cases e
      rw [tab_from, find_tab (Nat.zero_le i) (by omega : i < 0 + N)] at f
      cases f
      exact ⟨j, all i l⟩
    · exact absurd h (none x)

theorem go_sound (T : p.funcs = fills N fs) (s : Is N S v) : ∀ n, Good p N S fs v n
  | 0 => ⟨fun _ _ _ _ _ h => by cases h⟩
  | n + 1 => by
    have ih := go_sound T s n
    constructor
    intro d Γ e st ts pos ν k env x y B D E R φ h
    cases k with
    | zero => cases E
    | succ k =>
    have K := dens_kd s B D
    have more : ∀ i, i < N → (∀ k, bind ν d i k < N) ∧ Dens p N v (d + 1) (bind ν d i) (.name d :: Γ) (atomV i :: env) := fun i l =>
      ⟨fun k => by unfold bind; split; exact l; exact B k, ⟨_, _, rfl, ⟨Nat.lt_succ_self d, by simp [bind]⟩,
        dens_agree (fun k l => by simp [bind, Nat.ne_of_lt l]) (Nat.le_succ d) D⟩⟩
    have test : ∀ {c b} pos, eval p k env (fill N c) = .ok (.bool b) → Says N v d ν (go fs S n d Γ c [] [1] pos) (b = pos) := fun {c b} pos E => by
      have := ih.says (st := []) (ts := [1]) (pos := pos) B D E rfl
      rwa [has_one] at this
    have deep : ∀ {b i c} pos, i < N → eval p k (atomV i :: env) (fill N b) = .ok (.bool c) →
        Says N v (d + 1) (bind ν d i) (go fs S n (d + 1) (.name d :: Γ) b [] [1] pos) (c = pos) := fun {b i c} pos l E => by
      have := ih.says (st := []) (ts := [1]) (pos := pos) (more i l).1 (more i l).2 E rfl
      rwa [has_one] at this
    unfold go at h
    split at h
    · split at h
      · rename_i e1
        obtain ⟨z, e2, den⟩ := dens_nth D e1
        simp only [fill, evalAt, evalStep, evLocal, e2] at E
        cases E
        cases den
        obtain ⟨c, e3, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [← cellOf_val e3 rfl R]
        cases pos <;> simp [holds]
      · rename_i e1
        obtain ⟨z, e2, den⟩ := dens_nth D e1
        simp only [fill, evalAt, evalStep, evLocal, e2] at E
        cases E
        obtain ⟨k, env, D, E, _⟩ := den
        exact ih.says B D E R φ h
      · cases h
    · split at h <;> try cases h
      rename_i e1
      cases R
      rw [constOf_sound e1 D E]
      exact const_says _ rfl
    · split at h
      · cases E
        cases R
        exact const_says φ h
      · rename_i t _ i st _
        split at h <;> try cases h
        rename_i e1
        obtain ⟨vs, E', e2⟩ := bind_ok E
        cases e2
        obtain ⟨_, _, z, e3, e4, R⟩ := R
        cases e3
        obtain ⟨z', e5, E2⟩ := evals_nth E' e1
        rw [e4] at e5
        cases e5
        exact ih.says B D E2 R φ h
      · cases h
    · rename_i c a b
      obtain ⟨b, E1, E2⟩ := onBool_ok (r := eval p k env (fill N c)) (yes := fun _ => eval p k env (fill N a))
        (no := fun _ => eval p k env (fill N b)) E
      refine cond_says (test true E1) ?_ (fun q => ?_) (fun q => ?_) φ h
      · have := test false E1; simpa using this
      · subst q; exact ih.says B D E2 R
      · have q : b = false := by simpa using q
        subst q; exact ih.says B D E2 R
    · split at h <;> try cases h
      rename_i a b _ k1 e1
      obtain ⟨w, E1, E2⟩ := bind_ok E
      have i := kd_sound T n e1 k env K
      rw [show eval p k env (fill N a) = .ok w from E1] at i
      have D' : Dens p N v d ν (.clo Γ a k1 :: Γ) (w :: env) := ⟨w, env, rfl, ⟨k, env, D, E1, i⟩, D⟩
      exact ih.says B D' E2 R φ h
    · split at h <;> try cases h
      rename_i e1 e2
      obtain ⟨ws, E1, E2⟩ := bind_ok E
      simp only [T, nth_fills e2, frame_eq, List.append_nil] at E2
      exact ih.says B (dens_reverse (closures_sound T s B D e1 E1)) E2 R φ h
    · split at h <;> try cases h
      cases R
      cases k with
      | zero => cases E
      | succ k =>
      rcases quant_ok E with ⟨rfl, all⟩ | ⟨rfl, i, l, no⟩
      · refine pick_says (fun ψ g => ?_) (fun ψ g => ?_) φ h
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun _ i l => (deep true l (all i l) f g').mp rfl, fun _ => rfl⟩
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun c => (by cases c), fun ⟨i, l, c⟩ => (deep false l (all i l) f g').mpr c⟩
      · refine pick_says (fun ψ g => ?_) (fun ψ g => ?_) φ h
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun c => (by cases c), fun c => (deep true l no f g').mpr (c i l)⟩
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun _ => ⟨i, l, (deep false l no f g').mp rfl⟩, fun _ => rfl⟩
    · split at h <;> try cases h
      cases R
      cases k with
      | zero => cases E
      | succ k =>
      rcases quant_ok E with ⟨rfl, all⟩ | ⟨rfl, i, l, no⟩
      · refine pick_says (fun ψ g => ?_) (fun ψ g => ?_) φ h
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun c => (by cases c), fun ⟨i, l, c⟩ => (deep true l (all i l) f g').mpr c⟩
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun _ i l => (deep false l (all i l) f g').mp rfl, fun _ => rfl⟩
      · refine pick_says (fun ψ g => ?_) (fun ψ g => ?_) φ h
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun _ => ⟨i, l, (deep true l no f g').mp rfl⟩, fun _ => rfl⟩
        · obtain ⟨f, g', rfl⟩ := Option.map_eq_some_iff.mp g
          exact ⟨fun c => (by cases c), fun c => (deep false l no f g').mpr (c i l)⟩
    · obtain ⟨ws, E1, E2⟩ := bind_ok E
      split at h
      · obtain ⟨w, Ea, rfl⟩ := one_ok E1
        cases w with
        | con t vs =>
          simp only [apply, opProj] at E2
          split at E2 <;> cases E2
          rename_i e2
          exact ih.says (st := .proj _ :: st) B D Ea ⟨t, vs, _, rfl, e2, R⟩ φ h
        | _ => cases E2
      · split at h <;> try cases h
        rename_i e1
        obtain ⟨w, u, Ea, Eb, rfl⟩ := two_ok E1
        obtain ⟨_, rfl⟩ := nameOf_sound e1 D Eb
        cases w with
        | list xs =>
          change orFault (find _ xs) = _ at E2
          cases e2 : find (atomV (ν _)) xs with
          | none => rw [e2] at E2; cases E2
          | some z =>
            rw [e2] at E2
            cases E2
            exact ih.says (st := .get _ :: st) B D Ea ⟨xs, _, rfl, e2, R⟩ φ h
        | _ => cases E2
      · split at h <;> try cases h
        rename_i i k1 e1 e2
        obtain ⟨w, us, Ea, E3, rfl⟩ := evals_ok E1
        obtain ⟨u, z, Eb, Ec, rfl⟩ := two_ok E3
        obtain ⟨_, rfl⟩ := nameOf_sound e1 D Eb
        have im := kd_sound T n e2 k env K
        rw [show eval p k env (fill N _) = .ok w from Ea] at im
        obtain ⟨g, rfl, _⟩ := im
        obtain ⟨xs, z', e3, e4, R'⟩ := R
        cases E2
        cases e3
        rw [find_put (by
          intro q m
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
          exact ⟨_, _, rfl⟩)] at e4
        split at h
        · rename_i c
          cases Nat.beq_eq.mp c
          rw [ite_eq_left rfl] at e4
          cases e4
          exact ih.says B D Ec R' φ h
        · refine cond_says (Q := ν i = ν _) (fun ψ g => by cases g; exact Iff.rfl) (fun ψ g => by cases g; exact Iff.rfl) (fun q => ?_) (fun q => ?_) φ h
          · rw [ite_eq_left (by rw [q])] at e4
            cases e4
            exact ih.says B D Ec R'
          · rw [ite_eq_right fun c => q (atomV_inj.mp c).symm] at e4
            exact ih.says (st := .get _ :: _) B D Ea ⟨_, _, rfl, e4, R'⟩
      · split at h <;> try cases h
        rename_i c
        rename_i b j st
        obtain ⟨xs, z, e3, e4, R'⟩ := R
        obtain ⟨q, E3⟩ := made_at (B _) E e3 e4
        have D' : Dens p N v d ν (.name j :: Γ) (atomV (ν j) :: env) := ⟨_, _, rfl, ⟨Nat.blt_eq.mp c, rfl⟩, D⟩
        exact ih.says B D' E3 R' φ h
      · obtain ⟨w, Ea, rfl⟩ := one_ok E1
        cases R
        cases w with
        | bool b =>
          cases E2
          refine pick_says ?_ ?_ φ h
          · have := test false Ea; simpa using this
          · have := test true Ea; simpa using this
        | _ => cases E2
      · obtain ⟨w, u, Ea, Eb, rfl⟩ := two_ok E1
        cases R
        cases E2
        exact pick_says (equal_says T s ih B D Ea Eb) (equal_says T s ih B D Ea Eb) φ h
      · obtain ⟨w, u, Ea, Eb, rfl⟩ := two_ok E1
        cases R
        cases E2
        refine pick_says ?_ ?_ φ h
        · have := equal_says (pos := false) T s ih B D Ea Eb; simpa using this
        · have := equal_says (pos := true) T s ih B D Ea Eb; simpa using this
      · split at h <;> try cases h
        rename_i e1 e2
        obtain ⟨w, u, Ea, Eb, rfl⟩ := two_ok E1
        have i := kd_sound T n e1 k env K
        rw [show eval p k env (fill N _) = .ok w from Ea] at i
        obtain ⟨t, _, rfl⟩ := i
        cases k with
        | zero => cases Eb
        | succ k =>
        cases Eb
        cases E2
        cases R
        have m := tags_mem (u := t) e2
        refine pick_says ?_ ?_ φ h
        · rw [m]; exact ih.says (st := []) B D Ea rfl
        · rw [m]; exact ih.says (st := []) B D Ea rfl
      · cases h
    · cases h

end

end F0.V11.Family
