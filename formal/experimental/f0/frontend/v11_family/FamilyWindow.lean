import FamilyExpr

/-!
# Quantifiers and actions on a view

A guard may look at all atoms, and a view keeps only some. So what an expression gives on a state is seen on a view only if the view
keeps the right atoms: for a universal claim that is false, one where it fails. `wid` bounds how many atoms that takes,
for each result (`Wd`), and refuses an expression where no fixed number is enough, such as `all` under `exists`.
`Seen` is that statement, and `wid_seen` proves it.

`widA` does the same for an action. Whatever a step gives, a state, a fault or a gap, the same step of the view gives too, if
the view keeps the acting atoms and the atoms that decide the guards (`widA_seen`).
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

/-! ## Numbers of atoms -/

/-- How many atoms it takes to see that a Boolean is true, that it is false, and that it has no value. `none` says
that this cannot happen. -/
structure Wd where
  t : Option Nat
  f : Option Nat
  x : Nat

def Wd.lim (w : Wd) : Res V → Option Nat
  | .ok (.bool true) => w.t
  | .ok (.bool false) => w.f
  | _ => some w.x

def lplus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def lmax : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a

/-- `a` is no more than `b`. -/
def Most (a b : Option Nat) : Prop := ∀ k, a = some k → ∃ m, b = some m ∧ k ≤ m

theorem Most.refl (a) : Most a a := fun k h => ⟨k, h, Nat.le_refl k⟩
theorem Most.trans {a b c} (h : Most a b) (k : Most b c) : Most a c := fun n e => by
  obtain ⟨m, e, l⟩ := h n e
  obtain ⟨o, e, l'⟩ := k m e
  exact ⟨o, e, Nat.le_trans l l'⟩
theorem Most.left {a b} : Most a (lmax a b) := by
  rintro k rfl
  cases b <;> simp [lmax] <;> omega
theorem Most.right {a b} : Most b (lmax a b) := by
  rintro k rfl
  cases a <;> simp [lmax] <;> omega
theorem Most.nat {a b : Nat} (h : a ≤ b) : Most (some a) (some b) := by
  rintro k ⟨⟩
  exact ⟨b, rfl, h⟩

/-- `Q` holds of each view that keeps certain atoms, at most `l` of them. -/
def Seen (N : Nat) (Γ : List Sh) (env : List V) (l : Option Nat) (Q : List Nat → List V → Prop) : Prop :=
  ∃ (k : Nat) (W : List Nat), l = some k ∧ (W.length ≤ k ∧ ∀ i ∈ W, i < N) ∧ ∀ is, Win N is → (∀ i ∈ W, i ∈ is) → ∀ env', RelAll N is Γ env env' → Q is env'

section
variable {N : Nat} {Γ : List Sh} {env : List V} {l m : Option Nat} {P Q R : List Nat → List V → Prop}

theorem Seen.mono (h : Seen N Γ env l P) (le : Most l m) (k : ∀ is env', Win N is → RelAll N is Γ env env' → P is env' → Q is env') :
    Seen N Γ env m Q := by
  obtain ⟨n, W, e, len, h⟩ := h
  obtain ⟨n', e', le⟩ := le n e
  exact ⟨n', W, e', ⟨Nat.le_trans len.1 le, len.2⟩, fun is w sub env' r => k is env' w r (h is w sub env' r)⟩

theorem Seen.both (h : Seen N Γ env l P) (h' : Seen N Γ env m Q)
    (k : ∀ is env', Win N is → RelAll N is Γ env env' → P is env' → Q is env' → R is env') : Seen N Γ env (lplus l m) R := by
  obtain ⟨a, W, rfl, len, h⟩ := h
  obtain ⟨b, W', rfl, len', h'⟩ := h'
  refine ⟨a + b, W ++ W', rfl, ⟨by rw [List.length_append]; have := len.1; have := len'.1; omega, fun i hi =>
    (List.mem_append.mp hi).elim (len.2 i) (len'.2 i)⟩, fun is w sub env' r => ?_⟩
  exact k is env' w r (h is w (fun i hi => sub i (List.mem_append_left _ hi)) env' r)
    (h' is w (fun i hi => sub i (List.mem_append_right _ hi)) env' r)

theorem Seen.always {k} (h : ∀ is env', Win N is → RelAll N is Γ env env' → Q is env') : Seen N Γ env (some k) Q :=
  ⟨k, [], rfl, ⟨Nat.zero_le _, fun _ h => by cases h⟩, fun is w _ env' r => h is env' w r⟩

/-- Keep one more atom, and see what is true of it. -/
theorem Seen.keep {i k} (hi : i < N) (h : Seen N (.atom :: Γ) (atomV i :: env) (some k) P)
    (go : ∀ is env' j, Win N is → RelAll N is Γ env env' → is[j]? = some i → P is (atomV j :: env') → Q is env') :
    Seen N Γ env (some (k + 1)) Q := by
  obtain ⟨a, W, ⟨⟩, len, h⟩ := h
  refine ⟨_, i :: W, rfl, ⟨by simpa using len.1, fun j hj => (List.mem_cons.mp hj).elim (· ▸ hi) (len.2 j)⟩, fun is w sub env' r => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (sub i (by simp))
  refine go is env' j w r hj (h is w (fun i hi => sub i (List.mem_cons_of_mem _ hi)) _ ?_)
  exact ⟨_, _, _, _, rfl, rfl, ⟨j, i, hj, rfl, rfl⟩, r⟩
end

/-! ## Quantifiers -/

/-- The result of a quantifier whose first deciding element gives this. -/
def stopped : Res V → Res V
  | .ok (.bool b) => .ok (.bool b)
  | .ok _ => bad "quantifier body"
  | .fault => .fault
  | .gap g => .gap g

theorem quant_go {b : Bool} {f : V → Res V} {v vs} (h : f v = .ok (.bool b)) : quant b f (v :: vs) = quant b f vs := by
  simp only [quant, h]
  cases b <;> rfl

theorem quant_stop {b : Bool} {f : V → Res V} {v vs} (h : f v ≠ .ok (.bool b)) : quant b f (v :: vs) = stopped (f v) := by
  simp only [quant]
  generalize f v = r at h ⊢
  cases r with
  | ok v => cases v <;> first | rfl | (rename_i c; cases b <;> cases c <;> first | rfl | exact absurd rfl h)
  | fault => rfl
  | gap => rfl

theorem quant_atoms {b : Bool} {f : V → Res V} : ∀ n a,
    (quant b f ((List.range' a n).map atomV) = .ok (.bool b) ∧ ∀ i, a ≤ i → i < a + n → f (atomV i) = .ok (.bool b)) ∨
    ∃ i, a ≤ i ∧ i < a + n ∧ (∀ j, a ≤ j → j < i → f (atomV j) = .ok (.bool b)) ∧ f (atomV i) ≠ .ok (.bool b) ∧
      quant b f ((List.range' a n).map atomV) = stopped (f (atomV i))
  | 0, a => .inl ⟨rfl, fun i h k => by omega⟩
  | n + 1, a => by
    simp only [List.range'_succ, List.map_cons]
    by_cases go : f (atomV a) = .ok (.bool b)
    · rw [quant_go go]
      rcases quant_atoms (b := b) (f := f) n (a + 1) with ⟨e, h⟩ | ⟨i, h1, h2, h3, h4, h5⟩
      · refine .inl ⟨e, fun i x y => ?_⟩
        rcases Nat.lt_or_eq_of_le x with x | rfl
        · exact h i x (by omega)
        · exact go
      · refine .inr ⟨i, by omega, by omega, fun j x y => ?_, h4, h5⟩
        rcases Nat.lt_or_eq_of_le x with x | rfl
        · exact h3 j x y
        · exact go
    · exact .inr ⟨a, Nat.le_refl _, by omega, fun j x y => by omega, go, quant_stop go⟩

/-! ## Expressions that look at all atoms -/

def infs (i : Core → Option Sh) : List Core → Option (List Sh)
  | [] => some []
  | e :: es => match i e, infs i es with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- `all` for `b = true`, and `exists` for `false`. It must take no atoms to see that the body lets the loop go on. -/
def widQ (b : Bool) (w : Wd) : Option Wd :=
  match if b then w.t else w.f with
  | some (_ + 1) => none
  | _ => some (if b then ⟨some 0, w.f.map (· + 1), w.x + 1⟩ else ⟨w.t.map (· + 1), some 0, w.x + 1⟩)

def widIte (c a b : Wd) : Wd where
  t := lmax (lplus c.t a.t) (lplus c.f b.t)
  f := lmax (lplus c.t a.f) (lplus c.f b.f)
  x := max c.x (max (c.t.getD 0 + a.x) (c.f.getD 0 + b.x))

private def cardWidth (cap : Nat) : Wd := ⟨some 0, some (cap + 1), 0⟩

/-- A changing set whose members stay the same on a view. -/
def fixedDomain (n : Nat) (Γ : List Sh) (d : Core) : Option Sh :=
  match inf n Γ d with
  | some (.set s) => if s.whole then some s else none
  | _ => none

def FixedChoices (N : Nat) (is : List Nat) (s : Sh) (xs ys : List V) : Prop :=
  xs = ys ∧ ∀ v ∈ xs, Rel N is s v v

theorem fixedDomain_rel {N is n Γ d env env' k s} {p q : Prog}
    (h : fixedDomain n Γ d = some s) (le : n ≤ k)
    (W : Win N is) (R : RelAll N is Γ env env') :
    SameR (FixedChoices N is s) (elements (eval p k env (fill N d)))
      (elements (eval q k env' (fill is.length d))) := by
  unfold fixedDomain at h
  split at h <;> try cases h
  rename_i info
  split at h <;> cases h
  rename_i whole
  have r := inf_rel (p := p) (q := q) W info k le env env' R
  generalize eval p k env (fill N d) = x at r ⊢
  generalize eval q k env' (fill is.length d) = y at r ⊢
  cases x <;> cases y <;> first | exact r.elim | trivial | skip
  obtain ⟨xs, ys, rfl, rfl, vx, vy, m⟩ := r
  exact ⟨ascending_ext (vx.ordered whole) (vy.ordered whole) (fixed_mem W whole vx.fixed vy.fixed m),
    fun v mem => still_rel W (vx.fixed whole v mem)⟩

/-- The set is the same on both sides, including its order. The body
must need no witnesses to continue to the next member. -/
private def orderedWidth (b : Bool) (w : Wd) : Option Wd :=
  match if b then w.t else w.f with
  | some (_ + 1) => none
  | _ => some (if b then { w with t := some 0 } else { w with f := some 0 })

def wid (fs : List Core) : Nat → List Sh → Core → Option Wd
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .lit (.bool true) => some ⟨some 0, none, 0⟩
    | .lit (.bool false) => some ⟨none, some 0, 0⟩
    | .op .isEmpty [a] =>
      if chk n Γ a (.set .atom) then some (cardWidth 0)
      else if chk (n + 1) Γ (.op .isEmpty [a]) .bool then some ⟨some 0, some 0, 0⟩ else none
    | .op (.rel .le) [.op .len [a], .lit (.int (.ofNat cap))] => match n with
      | m + 1 => if chk m Γ a (.set .atom) then some (cardWidth cap) else none
      | _ => none
    | .op .not [a] => (wid fs n Γ a).map fun w => ⟨w.f, w.t, w.x⟩
    | .ite c a b => match wid fs n Γ c, wid fs n Γ a, wid fs n Γ b with
      | some c, some a, some b => some (widIte c a b)
      | _, _, _ => none
    | .all everyAtom b => (wid fs n (.atom :: Γ) b).bind (widQ true)
    | .exists_ everyAtom b => (wid fs n (.atom :: Γ) b).bind (widQ false)
    | .all d b => (fixedDomain n Γ d).bind fun s => (wid fs n (s :: Γ) b).bind (orderedWidth true)
    | .exists_ d b => (fixedDomain n Γ d).bind fun s => (wid fs n (s :: Γ) b).bind (orderedWidth false)
    | .call f es => match infs (inf n Γ) es, nth fs f with
      | some ss, some b => wid fs n ss.reverse b
      | _, _ => none
    | e => if chk (n + 1) Γ e .bool then some ⟨some 0, some 0, 0⟩ else none

/-- The programs of a family: one text, filled with each number of atoms. -/
structure Text (P : Nat → Prog) (fs : List Core) : Prop where
  funcs : ∀ N, (P N).funcs = fills N fs

theorem nth_fills {N f b} : ∀ {fs : List Core}, nth fs f = some b → nth (fills N fs) f = some (fill N b)
  | [], h => by cases h
  | e :: es, h => by
    cases f with
    | zero => cases h; rfl
    | succ f => exact nth_fills (fs := es) h

/-- The result with `N` atoms is seen on the views that keep enough of them. -/
def Shows (P : Nat → Prog) (N : Nat) (Γ : List Sh) (n : Nat) (e : Core) (w : Wd) : Prop :=
  ∀ k, n ≤ k → ∀ env, Seen N Γ env (w.lim (eval (P N) k env (fill N e))) fun is env' =>
    SameR (Rel N is .bool) (eval (P N) k env (fill N e)) (eval (P is.length) k env' (fill is.length e))

/-- A condition is true, false, or has no value. -/
theorem three (r : Res V) : r = .ok (.bool true) ∨ r = .ok (.bool false) ∨
    ((∀ w : Wd, w.lim r = some w.x) ∧ ∀ {N is r'}, SameR (Rel N is .bool) r r' →
      (r = .fault ∧ r' = .fault) ∨ ∃ g g', r = .gap g ∧ r' = .gap g') := by
  cases r with
  | ok v => cases v with
    | bool b => cases b <;> simp
    | _ =>
      refine .inr (.inr ⟨fun _ => rfl, fun {N is r'} h => ?_⟩)
      cases r' with
      | ok => obtain ⟨_, h, _⟩ := h; cases h
      | _ => exact h.elim
  | fault =>
    refine .inr (.inr ⟨fun _ => rfl, fun {N is r'} h => ?_⟩)
    cases r' <;> first | exact h.elim | exact .inl ⟨rfl, rfl⟩
  | gap g =>
    refine .inr (.inr ⟨fun _ => rfl, fun {N is r'} h => ?_⟩)
    cases r' <;> first | exact h.elim | exact .inr ⟨_, _, rfl, rfl⟩

theorem same_true {N is r} (h : SameR (Rel N is .bool) (.ok (.bool true)) r) : r = .ok (.bool true) := by
  cases r <;> first | exact h.elim | (obtain ⟨b, e, rfl⟩ := h; cases e; rfl)

theorem same_bool {N is r b} (h : SameR (Rel N is .bool) (.ok (.bool b)) r) : r = .ok (.bool b) := by
  cases r <;> first | exact h.elim | (obtain ⟨b, e, rfl⟩ := h; cases e; rfl)

theorem lim_ite_true {c a b : Wd} (r : Res V) : Most (lplus c.t (a.lim r)) ((widIte c a b).lim r) := by
  rcases three r with rfl | rfl | ⟨h, _⟩
  · exact .left
  · exact .left
  · rw [h, h]
    intro k e
    cases t : c.t <;> rw [t] at e <;> cases e
    refine ⟨_, rfl, ?_⟩
    simp only [widIte, t, Option.getD]
    omega

theorem lim_ite_false {c a b : Wd} (r : Res V) : Most (lplus c.f (b.lim r)) ((widIte c a b).lim r) := by
  rcases three r with rfl | rfl | ⟨h, _⟩
  · exact .right
  · exact .right
  · rw [h, h]
    intro k e
    cases t : c.f <;> rw [t] at e <;> cases e
    refine ⟨_, rfl, ?_⟩
    simp only [widIte, t, Option.getD]
    omega

theorem infs_rel {N is} {p q : Prog} (W : Win N is) {n Γ k env env'} (le : n ≤ k) (R : RelAll N is Γ env env') :
    ∀ {es ss}, infs (inf n Γ) es = some ss →
      SameR (RelAll N is ss) (evals (eval p k env) (fills N es)) (evals (eval q k env') (fills is.length es))
  | [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | e :: es, ss, h => by
    unfold infs at h
    split at h <;> cases h
    rename_i e1 e2
    simp only [fills, evals_cons]
    have a := inf_rel (p := p) (q := q) W (by first | exact e1 | exact e2) k le env env' R
    have b := infs_rel (p := p) (q := q) W le R (by first | exact e2 | exact e1)
    refine a.bind fun v w r => ?_
    refine b.bind fun vs ws rs => ?_
    exact ⟨v, w, vs, ws, rfl, rfl, r, rs⟩

section
variable {P : Nat → Prog} {fs : List Core} {N : Nat}

private theorem ordered_loop (b : Bool) {n Γ body s w w'} (h : Shows P N (s :: Γ) n body w)
    (q : orderedWidth b w = some w') {k} (le : n ≤ k) (env : List V) (xs : List V) :
    let f := fun M e v => eval (P M) k (v :: e) (fill M body)
    Seen N Γ env (w'.lim (quant b (f N env) xs)) fun is env' =>
      (∀ v ∈ xs, Rel N is s v v) →
      SameR (Rel N is .bool) (quant b (f N env) xs) (quant b (f is.length env') xs) := by
  intro f
  induction xs with
  | nil =>
    unfold orderedWidth at q
    split at q <;> cases q
    cases b <;> exact Seen.always (k := 0) fun _ _ _ _ _ => ⟨_, rfl, rfl⟩
  | cons v xs ih =>
    obtain ⟨m, ids, lim, len, bodySeen⟩ := h k le (v :: env)
    change w.lim (f N env v) = some m at lim
    have one := fun is (W : Win N is) sub env' (R : RelAll N is Γ env env') (r : Rel N is s v v) =>
      bodySeen is W sub (v :: env') ⟨_, _, _, _, rfl, rfl, r, R⟩
    by_cases go : f N env v = .ok (.bool b)
    · rw [quant_go go]
      have zero : m = 0 := by
        rw [go] at lim
        unfold orderedWidth at q
        cases b <;> simp only [Wd.lim] at lim <;> simp only [lim] at q <;> cases m <;> first | rfl | cases q
      have : ids = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
      subst ids
      refine ih.mono (.refl _) fun is env' W R tail rel => ?_
      have same : SameR (Rel N is .bool) (f N env v) (f is.length env' v) :=
        one is W (fun _ m => by cases m) env' R (rel v List.mem_cons_self)
      rw [go] at same
      rw [quant_go (same_bool same)]
      exact tail fun _ m => rel _ (List.mem_cons_of_mem _ m)
    · rw [quant_stop go]
      have bound : w'.lim (stopped (f N env v)) = some m := by
        rw [← lim]
        generalize f N env v = r at go ⊢
        unfold orderedWidth at q
        split at q <;> cases q
        cases r with
        | ok v => cases v <;> first | (cases b <;> rfl) | (rename_i c; cases b <;> cases c <;> first | rfl | exact absurd rfl go)
        | _ => cases b <;> rfl
      refine ⟨m, ids, bound, len, fun is W sub env' R rel => ?_⟩
      have same : SameR (Rel N is .bool) (f N env v) (f is.length env' v) :=
        one is W sub env' R (rel v List.mem_cons_self)
      have no : f is.length env' v ≠ .ok (.bool b) := by
        intro e
        rw [e] at same
        generalize f N env v = r at go same
        cases r <;> first | exact same.elim | (obtain ⟨c, rfl, he⟩ := same; cases he; exact go rfl)
      rw [quant_stop no]
      generalize f N env v = r at same ⊢
      generalize f is.length env' v = r' at same ⊢
      cases r <;> cases r' <;> try exact same.elim
      · obtain ⟨c, rfl, rfl⟩ := same
        exact ⟨c, rfl, rfl⟩
      · trivial
      · trivial

private theorem ordered_seen (b : Bool) {n Γ d body s w w'} (dom : fixedDomain n Γ d = some s)
    (h : Shows P N (s :: Γ) n body w) (q : orderedWidth b w = some w') :
    Shows P N Γ (n + 1) (if b then .all d body else .exists_ d body) w' := by
  intro k le env
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let domain := fun M e => elements (eval (P M) k e (fill M d))
  let f := fun M e v => eval (P M) k (v :: e) (fill M body)
  have step : ∀ M e, eval (P M) (k + 1) e (fill M (if b then .all d body else .exists_ d body)) =
      (domain M e).bind (quant b (f M e)) := by
    intro M e
    cases b <;> rfl
  have see : ∀ is env', Win N is → RelAll N is Γ env env' →
      SameR (FixedChoices N is s) (domain N env) (domain is.length env') :=
    fun _ _ W R => fixedDomain_rel dom (by omega) W R
  simp only [step]
  generalize domain N env = r at see ⊢
  cases r with
  | fault | gap =>
    refine Seen.always (k := w'.x) fun is env' W R => ?_
    have t := see is env' W R
    generalize domain is.length env' = y at t ⊢
    cases y <;> first | exact t.elim | trivial
  | ok xs =>
    refine (ordered_loop b h q (k := k) (by omega) env xs).mono (.refl _) fun is env' W R same => ?_
    have t := see is env' W R
    generalize domain is.length env' = y at t ⊢
    cases y <;> try exact t.elim
    obtain ⟨rfl, rel⟩ := t
    exact same rel

theorem quant_seen (b : Bool) {n Γ body w w'} (h : Shows P N (.atom :: Γ) n body w) (q : widQ b w = some w') {k} (le : n ≤ k) (env) :
    let run := fun (M : Nat) (e : List V) => quant b (fun v => eval (P M) k (v :: e) (fill M body)) (atoms M)
    Seen N Γ env (w'.lim (run N env)) fun is env' => SameR (Rel N is .bool) (run N env) (run is.length env') := by
  intro run
  have spec := fun i => h k le (atomV i :: env)
  have go : ∀ i, eval (P N) k (atomV i :: env) (fill N body) = .ok (.bool b) → ∀ is, Win N is → ∀ env' j, RelAll N is Γ env env' →
      is[j]? = some i → eval (P is.length) k (atomV j :: env') (fill is.length body) = .ok (.bool b) := by
    intro i e is W env' j R at_
    obtain ⟨m, S, lim, len, s⟩ := spec i
    have zero : m = 0 := by
      rw [e] at lim
      unfold widQ at q
      cases b <;> simp only [Wd.lim] at lim <;> simp only [lim] at q <;> cases m <;> first | rfl | cases q
    have : S = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
    subst this
    have := s is W (fun _ h => by cases h) (atomV j :: env') ⟨_, _, _, _, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, R⟩
    rw [e] at this
    exact same_bool this
  change Seen N Γ env (w'.lim (quant b _ (atoms N))) fun is env' => SameR _ (quant b _ (atoms N)) (quant b _ (atoms is.length))
  rw [atoms_range]
  rcases quant_atoms (b := b) (f := fun v => eval (P N) k (v :: env) (fill N body)) N 0 with ⟨e, all⟩ | ⟨i, _, hi, before, no, e⟩
  · rw [e]
    have : w'.lim (.ok (.bool b)) = some 0 := by
      unfold widQ at q
      split at q <;> cases q
      cases b <;> rfl
    rw [this]
    refine .always fun is env' W R => ?_
    rw [atoms_range]
    rcases quant_atoms (b := b) (f := fun v => eval (P is.length) k (v :: env') (fill is.length body)) is.length 0 with
      ⟨e', _⟩ | ⟨j, _, hj, _, no, _⟩
    · rw [e']; exact ⟨b, rfl, rfl⟩
    · have at_ := List.getElem?_eq_getElem (l := is) (i := j) (by omega)
      exact absurd (go _ (all _ (Nat.zero_le _) (by have := W.small _ (List.mem_of_getElem? at_); omega)) is W env' j R at_) no
  · rw [e]
    have at_i := spec i
    have bound : ∀ a, w.lim (eval (P N) k (atomV i :: env) (fill N body)) = some a →
        Most (some (a + 1)) (w'.lim (stopped (eval (P N) k (atomV i :: env) (fill N body)))) := by
      intro a la
      generalize eval (P N) k (atomV i :: env) (fill N body) = r at la no ⊢
      unfold widQ at q
      split at q <;> cases q
      rcases three r with rfl | rfl | ⟨x, _⟩
      · cases b
        · simp only [Wd.lim] at la
          simp [stopped, Wd.lim, la, Most]
        · exact absurd rfl no
      · cases b
        · exact absurd rfl no
        · simp only [Wd.lim] at la
          simp [stopped, Wd.lim, la, Most]
      · rw [x] at la
        cases la
        have : ∀ u : Wd, u.lim (stopped r) = some u.x := by
          intro u
          cases r with
          | ok v => cases v with
            | bool c => cases c <;> (have := x ⟨none, none, 0⟩; cases this)
            | _ => rfl
          | _ => rfl
        rw [this]
        cases b <;> exact .nat (Nat.le_refl _)
    obtain ⟨a, _, la, _, _⟩ := id at_i
    rw [la] at at_i
    refine (at_i.keep (by omega) (Q := fun is env' => SameR (Rel N is .bool) (stopped (eval (P N) k (atomV i :: env) (fill N body)))
      (quant b (fun v => eval (P is.length) k (v :: env') (fill is.length body)) (atoms is.length))) ?_).mono (bound a la)
        fun _ _ _ _ h => h
    intro is env' j W R at_ same
    have hj := (List.getElem?_eq_some_iff.mp at_).1
    have stop : eval (P is.length) k (atomV j :: env') (fill is.length body) ≠ .ok (.bool b) := by
      intro e'
      rw [e'] at same
      apply no
      generalize eval (P N) k (atomV i :: env) (fill N body) = r at same ⊢
      cases r <;> first | exact same.elim | (obtain ⟨c, rfl, e⟩ := same; cases e; rfl)
    rw [atoms_range]
    rcases quant_atoms (b := b) (f := fun v => eval (P is.length) k (v :: env') (fill is.length body)) is.length 0 with
      ⟨_, all⟩ | ⟨j', _, hj', before', no', e'⟩
    · exact absurd (all j (Nat.zero_le _) (by omega)) stop
    · have : j' = j := by
        rcases Nat.lt_trichotomy j' j with lt | eq | gt
        · have at' := List.getElem?_eq_getElem (l := is) (i := j') (by omega)
          refine absurd (go _ (before _ (Nat.zero_le _) ?_) is W env' j' R at') no'
          have := List.pairwise_iff_getElem.mp W.rising j' j (by omega) hj lt
          rwa [(List.getElem?_eq_some_iff.mp at_).2] at this
        · exact eq
        · exact absurd (before' j (Nat.zero_le _) gt) stop
      subst this
      rw [e']
      generalize eval (P N) k (atomV i :: env) (fill N body) = r at same ⊢
      generalize eval (P is.length) k (atomV j' :: env') (fill is.length body) = r' at same ⊢
      cases r <;> cases r' <;> try exact same.elim
      · obtain ⟨c, rfl, rfl⟩ := same
        exact ⟨c, rfl, rfl⟩
      · trivial
      · trivial

theorem ite_seen {n Γ c a b wc wa wb} (hc : Shows P N Γ n c wc) (ha : Shows P N Γ n a wa) (hb : Shows P N Γ n b wb) :
    Shows P N Γ (n + 1) (.ite c a b) (widIte wc wa wb) := by
  intro k le env
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc := hc k (by omega) env
  have ha := ha k (by omega) env
  have hb := hb k (by omega) env
  have step : ∀ M e, eval (P M) (k + 1) e (fill M (.ite c a b)) =
      onBool (eval (P M) k e (fill M c)) (fun _ => eval (P M) k e (fill M a)) (fun _ => eval (P M) k e (fill M b)) .fault .gap :=
    fun _ _ => by simp only [fill]; rfl
  simp only [step]
  rcases three (eval (P N) k env (fill N c)) with e | e | ⟨x, y⟩
  · rw [e] at hc ⊢
    refine (hc.both ha fun is env' W R s s' => ?_).mono (lim_ite_true _) fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · rw [e] at hc ⊢
    refine (hc.both hb fun is env' W R s s' => ?_).mono (lim_ite_false _) fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · rw [x] at hc
    have : Most (some wc.x) ((widIte wc wa wb).lim (onBool (eval (P N) k env (fill N c)) (fun _ => eval (P N) k env (fill N a))
        (fun _ => eval (P N) k env (fill N b)) .fault .gap)) := by
      have lim : (widIte wc wa wb).lim (onBool (eval (P N) k env (fill N c)) (fun _ => eval (P N) k env (fill N a))
          (fun _ => eval (P N) k env (fill N b)) .fault .gap) = some (widIte wc wa wb).x := by
        generalize eval (P N) k env (fill N c) = r at x ⊢
        cases r with
        | ok v => cases v <;> first | rfl | (rename_i c; cases c <;> (have := x ⟨none, none, 0⟩; cases this))
        | _ => rfl
      rw [lim]
      exact .nat (by simp only [widIte]; omega)
    refine hc.mono this fun is env' W R s => ?_
    rcases y s with ⟨a, b⟩ | ⟨g, g', a, b⟩ <;> rw [a, b] <;> trivial

/-- Distinct members with distinct images cannot outnumber the target list. -/
private theorem count_images (r : V → V → Prop)
    (inj : ∀ {x x' y}, r x y → r x' y → x = x') :
    ∀ {xs ys : List V}, xs.Nodup → (∀ x ∈ xs, ∃ y ∈ ys, r x y) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, nd, h => by
    classical
    obtain ⟨y, m, xy⟩ := h x (by simp)
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have shorter := count_images r inj (ys := ys.erase y) rest fun z hz => by
      obtain ⟨w, mw, zw⟩ := h z (List.mem_cons_of_mem _ hz)
      have ne : w ≠ y := by
        rintro rfl
        exact fresh ((inj zw xy) ▸ hz)
      exact ⟨w, (List.mem_erase_of_ne ne).mpr mw, zw⟩
    rw [List.length_erase_of_mem m] at shorter
    have := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

private theorem pick_atoms {N} : ∀ xs : List V, (∀ v ∈ xs, v ∈ atoms N) →
    ∃ ids : List Nat, ids.length = xs.length ∧ (∀ i ∈ ids, i < N) ∧ ∀ v ∈ xs, ∃ i ∈ ids, v = atomV i
  | [], _ => ⟨[], by simp⟩
  | x :: xs, h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨ids, len, small, all⟩ := pick_atoms xs fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨i :: ids, by simp [len], List.forall_mem_cons.mpr ⟨List.mem_range.mp hi, small⟩, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, by simp, rfl⟩
    · obtain ⟨j, hj, eq⟩ := all v hv
      exact ⟨j, List.mem_cons_of_mem _ hj, eq⟩

private def atMost (cap : Nat) : V → Res V
  | .list xs => .ok (.bool (decide (xs.length ≤ cap)))
  | _ => bad "operand shape"

/-- Restricting the set cannot increase its size. In the other direction, a
failed bound survives every view keeping the first `cap + 1` members. -/
private theorem card_seen {N Γ env cap} {v : Res V} {g : List Nat → List V → Res V}
    (agree : ∀ is env', Win N is → RelAll N is Γ env env' → SameR (Rel N is (.set .atom)) v (g is env')) :
    Seen N Γ env ((cardWidth cap).lim (v.bind (atMost cap))) fun is env' =>
      SameR (Rel N is .bool) (v.bind (atMost cap)) ((g is env').bind (atMost cap)) := by
  cases v with
  | fault | gap =>
    all_goals
      refine Seen.always (k := 0) fun is env' W R => ?_
      have h := agree is env' W R
      generalize g is env' = r at h ⊢
      cases r <;> first | exact h.elim | trivial
  | ok v =>
    by_cases good : ∃ xs, v = .list xs ∧ ValidSet N .atom xs
    · obtain ⟨xs, rfl, valid⟩ := good
      obtain ⟨nd, domain⟩ := valid.1 rfl
      by_cases fit : xs.length ≤ cap
      · simp only [Res.bind, atMost, decide_eq_true fit]
        refine Seen.always (k := 0) fun is env' W R => ?_
        have h := agree is env' W R
        generalize g is env' = z at h ⊢
        cases z with
        | ok u =>
          obtain ⟨_, ys, e, rfl, _, vy, mem⟩ := h
          cases e
          have sub : ys.length ≤ xs.length := by
            refine count_images (fun y x => Rel N is .atom x y)
              (fun a b => (rel_eq W rfl a b).mp rfl) (vy.1 rfl).1 ?_
            intro y hy
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((vy.1 rfl).2 y hy)
            have hj := List.mem_range.mp hj
            have r : Rel N is .atom (atomV is[j]) (atomV j) := ⟨j, _, List.getElem?_eq_getElem hj, rfl, rfl⟩
            exact ⟨_, (mem _ _ r).mpr hy, r⟩
          exact ⟨true, rfl, by simp [Nat.le_trans sub fit]⟩
        | _ => exact h.elim
      · let first := xs.take (cap + 1)
        have sub : first.Sublist xs := List.take_sublist _ _
        obtain ⟨ids, len, small, all⟩ := pick_atoms first fun v hv => domain v (sub.subset hv)
        have size : first.length = cap + 1 := by simp [first]; omega
        simp only [Res.bind, atMost, decide_eq_false fit]
        refine ⟨cap + 1, ids, rfl, ⟨by omega, small⟩, ?_⟩
        intro is W keep env' R
        have h := agree is env' W R
        generalize g is env' = z at h ⊢
        cases z with
        | ok u =>
          obtain ⟨_, ys, e, rfl, _, _, mem⟩ := h
          cases e
          have many : first.length ≤ ys.length := by
            refine count_images (Rel N is .atom)
              (fun a b => (rel_eq W rfl a b).mpr rfl) (nd.sublist sub) ?_
            intro x hx
            obtain ⟨i, hi, rfl⟩ := all x hx
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (keep i hi)
            have r : Rel N is .atom (atomV i) (atomV j) := ⟨j, i, hj, rfl, rfl⟩
            exact ⟨_, (mem _ _ r).mp (sub.subset hx), r⟩
          exact ⟨false, rfl, by simp [show ¬ys.length ≤ cap by omega]⟩
        | _ => exact h.elim
    · have lim : ∃ k, (cardWidth cap).lim (atMost cap v) = some k := by
        cases v <;> first | exact ⟨0, rfl⟩ | skip
        rename_i xs
        by_cases fit : xs.length ≤ cap <;> simp [atMost, cardWidth, Wd.lim, fit]
      obtain ⟨k, hk⟩ := lim
      simp only [Res.bind, hk]
      refine Seen.always fun is env' W R => ?_
      have h := agree is env' W R
      generalize g is env' = z at h ⊢
      cases z with
      | ok => obtain ⟨xs, _, eq, _, vx, _⟩ := h; exact (good ⟨xs, eq, vx⟩).elim
      | _ => exact h.elim

private theorem empty_eval (p : Prog) (k : Nat) (env : List V) (M : Nat) (a : Core) :
    eval p (k + 1) env (fill M (.op .isEmpty [a])) = (eval p k env (fill M a)).bind (atMost 0) := by
  simp only [fill, fills, evalAt, evalStep, evals_cons]
  change ((eval p k env (fill M a)).bind _).bind _ = _
  cases eval p k env (fill M a) with
  | ok v =>
    cases v <;> try rfl
    rename_i xs
    cases xs <;> rfl
  | _ => rfl

private theorem size_eval (p : Prog) (k : Nat) (env : List V) (M : Nat) (a : Core) (cap : Nat) :
    eval p (k + 2) env (fill M (.op (.rel .le) [.op .len [a], .lit (.int (.ofNat cap))])) =
      (eval p k env (fill M a)).bind (atMost cap) := by
  have len : (interp p (k + 1)).ev env (.op .len [fill M a]) =
      (eval p k env (fill M a)).bind fun v => apply .len [v] := by
    change eval p (k + 1) env _ = _
    simp only [evalAt, evalStep, evals_cons]
    change ((eval p k env (fill M a)).bind _).bind _ = _
    cases eval p k env (fill M a) <;> rfl
  simp only [fill, fills, evalAt, evalStep, evals_cons, len]
  cases eval p k env (fill M a) with
  | ok v =>
    cases v <;> try rfl
    rename_i xs
    change Res.ok (V.bool (ile (.ofNat xs.length) (.ofNat cap))) = .ok (.bool (decide (xs.length ≤ cap)))
    simp only [ile, icmp]
    cases h : ncmp xs.length cap
    · have := ncmp_lt.mp h; simp; omega
    · have := ncmp_eq.mp h; simp; omega
    · have swap := ncmp_swap xs.length cap
      rw [h] at swap
      have := ncmp_lt.mp swap.symm
      simp; omega
  | _ => rfl

private theorem chk_shows {n Γ e} (c : chk n Γ e .bool = true) :
    Shows P N Γ n e ⟨some 0, some 0, 0⟩ := by
  intro k le env
  have : Wd.lim ⟨some 0, some 0, 0⟩ (eval (P N) k env (fill N e)) = some 0 := by
    rcases three (eval (P N) k env (fill N e)) with e | e | ⟨e, _⟩
    · rw [e]; rfl
    · rw [e]; rfl
    · exact e _
  rw [this]
  exact .always fun is env' W R => chk_rel W c k le env env' R

theorem wid_seen (T : Text P fs) : ∀ {n Γ e w}, wid fs n Γ e = some w → Shows P N Γ n e w
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, e, w, h => by
    unfold wid at h
    split at h
    · cases h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Seen.always (k := 0) fun _ _ _ _ => ⟨true, rfl, rfl⟩
    · cases h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Seen.always (k := 0) fun _ _ _ _ => ⟨false, rfl, rfl⟩
    · rename_i a
      split at h
      · cases h
        rename_i info
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [empty_eval]
        exact card_seen (g := fun is env' => eval (P is.length) k env' (fill is.length a))
          fun _ _ W R => chk_rel W info k (by omega) _ _ R
      · split at h <;> cases h
        exact chk_shows (by assumption)
    · rename_i a cap
      split at h <;> try cases h
      split at h <;> cases h
      rename_i info
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp only [size_eval]
      exact card_seen (g := fun is env' => eval (P is.length) k env' (fill is.length a))
        fun _ _ W R => chk_rel W info k (by omega) _ _ R
    · rename_i a
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h := wid_seen T hu k (by omega) env
      have step : ∀ M e, eval (P M) (k + 1) e (fill M (.op .not [a])) =
          (eval (P M) k e (fill M a)).bind fun v => apply .not [v] := fun M e => by
        simp only [fill, fills, evalAt, evalStep, evals_cons]
        change ((eval (P M) k e (fill M a)).bind _).bind _ = _
        cases eval (P M) k e (fill M a) <;> rfl
      simp only [step]
      have lim : Wd.lim ⟨u.f, u.t, u.x⟩ ((eval (P N) k env (fill N a)).bind fun v => apply .not [v]) =
          u.lim (eval (P N) k env (fill N a)) := by
        generalize eval (P N) k env (fill N a) = r
        cases r with
        | ok v => cases v <;> first | rfl | (rename_i c; cases c <;> rfl)
        | _ => rfl
      rw [lim]
      refine h.mono (.refl _) fun is env' W R s => s.bind fun v w r => ?_
      obtain ⟨b, rfl, rfl⟩ := r
      exact ⟨!b, rfl, rfl⟩
    · split at h <;> cases h
      exact ite_seen (wid_seen T (by assumption)) (wid_seen T (by assumption)) (wid_seen T (by assumption))
    · obtain ⟨u, h, q⟩ := Option.bind_eq_some_iff.mp h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
        have : n ≠ 0 := by rintro rfl; cases h
        omega⟩
      exact quant_seen true (wid_seen T h) q (k := k + 1) (by omega) env
    · obtain ⟨u, h, q⟩ := Option.bind_eq_some_iff.mp h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
        have : n ≠ 0 := by rintro rfl; cases h
        omega⟩
      exact quant_seen false (wid_seen T h) q (k := k + 1) (by omega) env
    · obtain ⟨s, dom, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, checked, q⟩ := Option.bind_eq_some_iff.mp h
      exact ordered_seen true dom (wid_seen T checked) q
    · obtain ⟨s, dom, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, checked, q⟩ := Option.bind_eq_some_iff.mp h
      exact ordered_seen false dom (wid_seen T checked) q
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b e1 e2
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have step : ∀ M e, eval (P M) (k + 1) e (fill M (.call f es)) =
          (evals (eval (P M) k e) (fills M es)).bind fun vs => eval (P M) k vs.reverse (fill M b) := fun M e => by
        simp only [fill, evalAt, evalStep, evCall, T.funcs, nth_fills (by first | exact e1 | exact e2)]
        congr 1
        funext vs
        rw [frame_eq, List.append_nil]
        rfl
      simp only [step]
      have args : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        infs_rel (p := P N) (q := P is.length) W (show n ≤ k by omega) R (by first | exact e1 | exact e2)
      generalize evals (eval (P N) k env) (fills N es) = r at args ⊢
      cases r with
      | ok vs =>
        have h := wid_seen T h k (by omega) vs.reverse
        obtain ⟨a, S, la, len, s⟩ := h
        refine ⟨a, S, la, len, fun is W sub env' R => ?_⟩
        have args := args is env' W R
        dsimp only
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> try exact args.elim
        exact s is W sub _ (relAll_reverse args)
      | fault =>
        refine .always fun is env' W R => ?_
        have args := args is env' W R
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> first | exact args.elim | trivial
      | gap g =>
        refine .always fun is env' W R => ?_
        have args := args is env' W R
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> first | exact args.elim | trivial
    · split at h <;> cases h
      exact chk_shows (by assumption)
end

end F0.V11.Family
