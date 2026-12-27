import FamilyShape

/-!
# Expressions on a view

`fill N` turns the text of a program into the one with `N` atoms: `everyAtom` stands for the list of all atoms.
`chk fs n Γ e s` accepts an expression that reads and writes only at atoms it holds, and none that looks at all of them.
Such an expression gives the same on a state and on its view, up to `Rel` (`chk_rel`). So it faults on both or on neither.

`n` is fuel for the check. The evaluator must have at least as much, so its own fuel never runs out here.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

/-! ## The text of a program -/

/-- A mark that no compiled program holds. If one did, its text could not be written, and nothing would be proved. -/
@[match_pattern] abbrev everyAtom : Core := .enabled .unused

mutual
def fill (N : Nat) : Core → Core
  | everyAtom => .lit (.list (atoms N))
  | .op o es => .op o (fills N es)
  | .con t es => .con t (fills N es)
  | .list es => .list (fills N es)
  | .ite c a b => .ite (fill N c) (fill N a) (fill N b)
  | .let_ a b => .let_ (fill N a) (fill N b)
  | .match_ e arms => .match_ (fill N e) (fillArms N arms)
  | .call f es => .call f (fills N es)
  | .all d b => .all (fill N d) (fill N b)
  | .exists_ d b => .exists_ (fill N d) (fill N b)
  | .collect d b => .collect (fill N d) (fill N b)
  | e => e
def fills (N : Nat) : List Core → List Core
  | [] => []
  | e :: es => fill N e :: fills N es
def fillArms (N : Nat) : List (Pat × Option Core × Core) → List (Pat × Option Core × Core)
  | [] => []
  | (p, none, b) :: rest => (p, none, fill N b) :: fillArms N rest
  | (p, some g, b) :: rest => (p, some (fill N g), fill N b) :: fillArms N rest
end

/-! ## Results on both sides -/

def SameR {α β} (P : α → β → Prop) : Res α → Res β → Prop
  | .ok a, .ok b => P a b
  | .fault, .fault => True
  | .gap _, .gap _ => True
  | _, _ => False

theorem SameR.bind {α β γ δ} {P : α → β → Prop} {Q : γ → δ → Prop} {r r'} {f : α → Res γ} {g : β → Res δ}
    (h : SameR P r r') (k : ∀ a b, P a b → SameR Q (f a) (g b)) : SameR Q (r.bind f) (r'.bind g) := by
  cases r <;> cases r' <;> first | exact h.elim | exact trivial | exact k _ _ h

theorem SameR.mono {α β} {P Q : α → β → Prop} {r r'} (h : SameR P r r') (k : ∀ a b, P a b → Q a b) : SameR Q r r' := by
  cases r <;> cases r' <;> first | exact h.elim | exact trivial | exact k _ _ h

theorem evals_fills {N} {f : Core → Res V} : ∀ es, evals f (fills N es) = evals (fun e => f (fill N e)) es
  | [] => rfl
  | e :: es => by simp only [fills, evals, evals_fills es]

/-- Each expression against its shape. -/
def chks (f : Core → Sh → Bool) : List Core → List Sh → Bool
  | [], [] => true
  | e :: es, s :: ss => f e s && chks f es ss
  | _, _ => false

theorem evals_cons {f : Core → Res V} {e es} : evals f (e :: es) =
    (f e).bind fun v => (evals f es).bind fun vs => .ok (v :: vs) := by
  simp only [evals]
  cases f e <;> try rfl
  cases evals f es <;> rfl

theorem evals_rel {N is} {c : Core → Sh → Bool} {f g : Core → Res V} : ∀ {es ss},
    (∀ e ∈ es, ∀ s, c e s = true → SameR (Rel N is s) (f e) (g e)) → chks c es ss = true →
    SameR (RelAll N is ss) (evals f es) (evals g es)
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | e :: es, s :: ss, k, h => by
    have h := Bool.and_eq_true_iff.mp h
    rw [evals_cons, evals_cons]
    refine (k e (by simp) s h.1).bind fun v w r => ?_
    refine (evals_rel (fun e he => k e (List.mem_cons_of_mem _ he)) h.2).bind fun vs ws rs => ?_
    exact ⟨v, w, vs, ws, rfl, rfl, r, rs⟩

/-- The same for expressions of one shape. -/
theorem evals_each {N is s} {f g : Core → Res V} : ∀ {es : List Core},
    (∀ e ∈ es, SameR (Rel N is s) (f e) (g e)) →
    SameR (RelAll N is (es.map fun _ => s)) (evals f es) (evals g es)
  | [], _ => ⟨rfl, rfl⟩
  | e :: es, k => by
    rw [evals_cons, evals_cons]
    refine (k e (by simp)).bind fun v w r => ?_
    refine (evals_each fun e he => k e (List.mem_cons_of_mem _ he)).bind fun vs ws rs => ?_
    exact ⟨v, w, vs, ws, rfl, rfl, r, rs⟩

theorem relAll_mem {N is s} (W : Win N is) (f : s.flat = true) : ∀ {es : List Core} {vs ws},
    RelAll N is (es.map fun _ => s) vs ws → ∀ x y, Rel N is s x y → (x ∈ vs ↔ y ∈ ws)
  | [], _, _, h, x, y, _ => by
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _ :: es, _, _, h, x, y, r => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    simp only [List.mem_cons, rel_eq W f r a, relAll_mem W f b x y r]

theorem relAll_nth {N is} : ∀ {ss : List Sh} {vs ws i s}, RelAll N is ss vs ws → nth ss i = some s →
    ∃ v w, nth vs i = some v ∧ nth ws i = some w ∧ Rel N is s v w
  | [], _, _, _, _, _, h => by cases h
  | s :: ss, _, _, 0, _, h, e => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, _⟩ := h
    cases e
    exact ⟨v, w, rfl, rfl, a⟩
  | s :: ss, _, _, i + 1, _, h, e => by
    obtain ⟨v, w, vs, ws, rfl, rfl, _, b⟩ := h
    exact relAll_nth (ss := ss) (i := i) b e

theorem relAll_append {N is} : ∀ {ss tt : List Sh} {vs ws vs' ws'}, RelAll N is ss vs ws → RelAll N is tt vs' ws' →
    RelAll N is (ss ++ tt) (vs ++ vs') (ws ++ ws')
  | [], _, _, _, _, _, h, k => by
    obtain ⟨rfl, rfl⟩ := h
    exact k
  | s :: ss, _, _, _, _, _, h, k => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    exact ⟨v, w, _, _, rfl, rfl, a, relAll_append (ss := ss) b k⟩

theorem relAll_reverse {N is} : ∀ {ss : List Sh} {vs ws}, RelAll N is ss vs ws → RelAll N is ss.reverse vs.reverse ws.reverse
  | [], _, _, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | s :: ss, _, _, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    simp only [List.reverse_cons]
    exact relAll_append (relAll_reverse (ss := ss) b) ⟨v, w, [], [], rfl, rfl, a, rfl, rfl⟩

theorem frame_eq : ∀ vs env, frame vs env = vs.reverse ++ env
  | [], _ => rfl
  | v :: vs, env => by simp [frame, frame_eq vs]

/-! ## Maps of all atoms -/

theorem cmp_atom {i j : Nat} : V.cmp (atomV i) (atomV j) = ncmp i j := Elems.order i j

def tabFrom (a n : Nat) (f : Nat → V) : List V := (List.range' a n).map fun i => pairOf (atomV i) (f i)

theorem tab_from {n f} : tab n f = tabFrom 0 n f := by rw [tab, tabFrom, List.range_eq_range']

theorem find_tab {f : Nat → V} {i} : ∀ {n a}, a ≤ i → i < a + n → find (atomV i) (tabFrom a n f) = some (f i)
  | 0, a, h, k => by omega
  | n + 1, a, h, k => by
    simp only [tabFrom, List.range'_succ, List.map_cons, find_cons, atomV_inj]
    split
    · rename_i e; rw [e]
    · rename_i ne; exact find_tab (by omega) (by omega)

theorem find_none {f : Nat → V} {i} : ∀ {n a}, i < a → find (atomV i) (tabFrom a n f) = none
  | 0, a, h => by rfl
  | n + 1, a, h => by
    simp only [tabFrom, List.range'_succ, List.map_cons, find_cons, atomV_inj]
    rw [ite_eq_right (by omega)]
    exact find_none (by omega)

def upd (f : Nat → V) (i : Nat) (v : V) (j : Nat) : V := if j = i then v else f j

theorem tabFrom_congr {f g : Nat → V} {n a} (h : ∀ i, a ≤ i → f i = g i) : tabFrom a n f = tabFrom a n g :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range'_1.mp hi).1]

theorem put_tab {f : Nat → V} {i v} : ∀ {n a}, a ≤ i → i < a + n → put (atomV i) v (tabFrom a n f) = tabFrom a n (upd f i v)
  | 0, a, h, k => by omega
  | n + 1, a, h, k => by
    simp only [tabFrom, List.range'_succ, List.map_cons, put_cons, cmp_atom]
    rcases Nat.lt_or_eq_of_le h with lt | rfl
    · have : ncmp i a = .gt := by
        rw [← ncmp_swap, ncmp_lt.mpr lt]; rfl
      simp only [this]
      congr 1
      · rw [upd, ite_eq_right (by omega)]
      · exact put_tab (by omega) (by omega)
    · simp only [ncmp_eq.mpr rfl]
      congr 1
      · rw [upd, ite_eq_left rfl]
      · exact tabFrom_congr fun j hj => (ite_eq_right (by omega)).symm

theorem put_first {f : Nat → V} {a n v} : put (atomV a) v (tabFrom (a + 1) n f) = pairOf (atomV a) v :: tabFrom (a + 1) n f := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [tabFrom, List.range'_succ, List.map_cons, put_cons, cmp_atom]
    rw [ncmp_lt.mpr (by omega)]

theorem buildMap_tab {f : Nat → V} : ∀ {n a}, buildMap (tabFrom a n f) = .ok (tabFrom a n f)
  | 0, _ => rfl
  | n + 1, a => by
    have ih := buildMap_tab (f := f) (n := n) (a := a + 1)
    have absent := find_none (f := f) (i := a) (n := n) (a := a + 1) (by omega)
    have first := put_first (f := f) (a := a) (n := n) (v := f a)
    change buildMap (pairOf (atomV a) (f a) :: tabFrom (a + 1) n f) = .ok (pairOf (atomV a) (f a) :: tabFrom (a + 1) n f)
    simp only [pairOf, buildMap, ih]
    change (match find (atomV a) (tabFrom (a + 1) n f) with
      | some _ => Res.fault
      | .none => Res.ok (put (atomV a) (f a) (tabFrom (a + 1) n f))) = _
    rw [absent]
    exact congrArg Res.ok first

theorem gather_tab {f : V → Res V} {g : Nat → V} : ∀ {n a}, (∀ i, f (atomV i) = .ok (.list [pairOf (atomV i) (g i)])) →
    gather f ((List.range' a n).map atomV) = .ok (tabFrom a n g)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [List.range'_succ, List.map_cons, gather, h, gather_tab (n := n) (a := a + 1) h]
    rfl

theorem atoms_range {N} : atoms N = (List.range' 0 N).map atomV := by rw [atoms, List.range_eq_range']

/-! ## The check -/

private def Sh.entry : Sh → Option Sh
  | .table s | .covered s => some s
  | _ => none

private theorem table_of_entry {N is m s x y} (h : Sh.entry m = some s) (r : Rel N is m x y) :
    Rel N is (.table s) x y := by
  cases m <;> cases h
  · exact r
  · exact r.2

/-- The shape of an expression that says it by itself. -/
def inf : Nat → List Sh → Core → Option Sh
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .var i => nth Γ i
    | .op (.proj i) [e] => match inf n Γ e with
      | some (.data [row]) => nth row i
      | _ => none
    | .op .get [m, k] => match inf n Γ m, inf n Γ k with
      | some t, some .atom => t.entry
      | some (.keyed size s), some key => if key.same (.data (List.replicate size [])) then some s else none
      | _, _ => none
    | _ => none

/-- Equality survives restriction for a fixed list of keys when it
survives at each entry. A worker map can lose the only differing key. -/
def Sh.comparable : Sh → Bool
  | .keyed _ s => s.comparable
  | .set s => s.whole
  | s => s.flat

private theorem tab_eq_iff {m : Nat} {f g : Nat → V} :
    tab m f = tab m g ↔ ∀ i, i < m → f i = g i := by
  refine ⟨@tab_inj _ m f g, fun h => List.map_congr_left fun i hi => ?_⟩
  rw [h i (List.mem_range.mp hi)]

/-- Two values of one shape with equality preserved in both directions. -/
def chkEq (c : Core → Sh → Bool) (i : Core → Option Sh) (a b : Core) : Bool :=
  match i a with
  | some s => s.comparable && c b s
  | none => match i b with
    | some s => s.comparable && c a s
    | none => c a .bool && c b .bool

def chkMem (c : Core → Sh → Bool) (i : Core → Option Sh) (a b : Core) : Bool :=
  match i a with
  | some s => c b (.set s)
  | none => match i b with
    | some (.set s) => c a s
    | _ => false

/-- Use a projected field or an operand as a candidate. The full expression
still has to check at the inferred set shape. -/
def setHint (i : Core → Option Sh) (a : Core) : Option Sh :=
  i a <|> match a with
    | .op _ [x, y] => i x <|> i y
    | _ => none

private def fixedEntry (s : Sh) : V → Bool
  | .con 0 [_, v] => s.still v
  | _ => false

/-- An interval enclosing every successful result. The evaluator still
performs its own overflow check on each operation. -/
def arithmeticHint (op : Arith) (a b c d : Int) : Option Sh :=
  match op with
  | .add => some (.range (a + c) (b + d))
  | .sub => some (.range (a - d) (b - c))
  | _ => none

/-- The operands can have different intervals. Always check both expressions
against their candidate shapes, including an integer literal. -/
def intHint (i : Core → Option Sh) : Core → Option Sh
  | .lit (.int n) => some (.range n n)
  | .op (.arith op _ _) [a, b] => match intHint i a, intHint i b with
    | some (.range l u), some (.range x y) => arithmeticHint op l u x y
    | _, _ => none
  | e => i e

def chkOp (c : Core → Sh → Bool) (i : Core → Option Sh) (deep : Bool) (o : Op) (es : List Core) (S : Sh) : Bool :=
  match o, es, S with
  | .put, [m, k, x], .table s => c m (.table s) && (c k .atom && c x s)
  | .put, [m, k, x], .keyed size s =>
      c m (.keyed size s) && (c k (.data (List.replicate size [])) && c x s)
  | .union, [a, b], .set s | .inter, [a, b], .set s | .diff, [a, b], .set s =>
    c a (.set s) && c b (.set s)
  | .toSet, [a], .set s => c a (.set s)
  | .isEmpty, [a], .bool => match setHint i a with
    | some (.set s) => s.whole && c a (.set s)
    | _ => false
  | .subset, [a, b], .bool => match setHint i a <|> setHint i b with
    | some (.set s) => s.whole && (c a (.set s) && c b (.set s))
    | _ => false
  | .not, [a], .bool => c a .bool
  | .eq, [a, b], .bool | .ne, [a, b], .bool => chkEq c i a b
  | .arith op _ _, [a, b], .range lo hi => match intHint i a, intHint i b with
    | some (.range l u), some (.range x y) => match arithmeticHint op l u x y with
      | some (.range p q) => decide (lo ≤ p ∧ q ≤ hi) && (c a (.range l u) && c b (.range x y))
      | _ => false
    | _, _ => false
  | .rel _, [a, b], .bool => match intHint i a, intHint i b with
    | some (.range l h), some (.range x y) => c a (.range l h) && c b (.range x y)
    | _, _ => false
  | .mem, [a, b], .bool => chkMem c i a b
  -- A map that gives each atom the same value.
  | .toMap, [.collect everyAtom (.list [.con 0 [.var 0, .lit v]])], .table s => deep && s.still v
  | .toMap, [.collect (.lit keys) (.list [.con 0 [.var 0, .lit v]])], .keyed size s =>
      deep && (keys.same (.list (@atoms atomElems size)) && s.still v)
  -- Restricting the worker domain must leave the lookup key unchanged.
  | .get, [.lit (.list rows), key], s => match i key with
    | some t => t.flat && t.whole && rows.all (fixedEntry s)
    | none => false
  | _, _, _ => false

/-- These patterns inspect only the tag and introduce no locals. -/
def chkArm (c : Core → Sh → Bool) (S : Sh) : Pat × Option Core × Core → Bool
  | (.wild, none, b) | (.con _ [], none, b) => c b S
  | _ => false

def infs (i : Core → Option Sh) : List Core → Option (List Sh)
  | [] => some []
  | e :: es => match i e, infs i es with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- An inferred interval can be used at a wider one. This does not
coerce the integer or change the set of choices for a binder. -/
def Sh.accepts (target source : Sh) : Bool :=
  source.same target || match source, target with
  | .range a b, .range c d => decide (c ≤ a ∧ b ≤ d)
  | _, _ => false

theorem accepted_rel {N is source target v w} (h : Sh.accepts target source = true)
    (r : Rel N is source v w) : Rel N is target v w := by
  unfold Sh.accepts at h
  rcases Bool.or_eq_true_iff.mp h with same | wider
  · exact same_sh same ▸ r
  split at wider <;> try cases wider
  rename_i a b c d
  have limits := of_decide_eq_true wider
  obtain ⟨rfl, inside⟩ := r
  refine ⟨rfl, ?_⟩
  simp only [rangeEntries, rangeSet, ite_true, List.mem_map, List.mem_range] at inside ⊢
  obtain ⟨i, hi, rfl⟩ := inside
  refine ⟨(a + i - c).toNat, by omega, ?_⟩
  congr 1
  change c + (↑(a + i - c).toNat : Int) = a + (i : Int)
  omega

def chk (fs : List Core) : Nat → List Sh → Core → Sh → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, S => (match inf (n + 1) Γ e with | some s => S.accepts s | none => false) || match e with
    | .lit v => S.still v
    | .con t es => match S with
      | .data rows => match nth rows t with
        | some row => chks (chk fs n Γ) es row
        | none => false
      | _ => false
    | .list es => match S with
      | .set s => s.flat && (es.all (chk fs n Γ · s) && (!(s.same .atom || s.whole) || Nat.ble es.length 1))
      | _ => false
    | .ite c a b => chk fs n Γ c .bool && (chk fs n Γ a S && chk fs n Γ b S)
    -- A literal set normalizes its list first, even if two choices alias.
    | .op .toSet [.list es] => match n, S with
      | m + 1, .set s => s.flat && es.all (chk fs m Γ · s)
      | _, _ => false
    | .op .toMap [.collect (.lit keys) (.list [.con 0 [.var 0, body]])] =>
      match S, n with
      | .keyed m s, k + 4 => keys.same (.list (@atoms atomElems m)) &&
          chk fs (k + 1) (.data (List.replicate m []) :: Γ) body s
      | _, _ => false
    | .op o es => chkOp (chk fs n Γ) (inf n Γ) (Nat.ble 4 n) o es S
    | .collect d (.list [.var 0]) => match S with
      | .set s => Nat.ble 2 n && chk fs n Γ d (.set s)
      | _ => false
    | .match_ e arms => match inf n Γ e with
      | some (.data rows) => rows.all List.isEmpty && arms.all (chkArm (chk fs n Γ) S)
      | _ => false
    | .call f es => match infs (inf n Γ) es, nth fs f with
      | some ss, some b => chk fs n ss.reverse b S
      | _, _ => false
    | everyAtom => S.same (.set .atom)
    | _ => false

/-! ## It is sound -/

section
variable {N : Nat} {is : List Nat} {p q : Prog}

/-- What the check of `e` against `s` means. -/
def Agree (N : Nat) (is : List Nat) (p q : Prog) (Γ : List Sh) (n : Nat) (e : Core) (s : Sh) : Prop :=
  ∀ k, n ≤ k → ∀ env env', RelAll N is Γ env env' →
    SameR (Rel N is s) (eval p k env (fill N e)) (eval q k env' (fill is.length e))

theorem evalAt {p : Prog} {n env e} : eval p (n + 1) env e = evalStep p (interp p n) env e := rfl

theorem relAt_one {row t vs ws} (h : RelAt N is [row] t vs ws) : RelAll N is row vs ws := by
  cases t with
  | zero => exact h
  | succ => exact h.elim

theorem relAt_nth : ∀ {rows t row vs ws}, nth rows t = some row → RelAll N is row vs ws → RelAt N is rows t vs ws
  | [], _, _, _, _, e, _ => by cases e
  | _ :: _, 0, _, _, _, e, h => by cases e; exact h
  | _ :: rs, t + 1, _, _, _, e, h => relAt_nth (rows := rs) (t := t) e h

theorem two (a b : Core) (s t : Sh) {k env env'} (h : SameR (Rel N is s) (eval p k env (fill N a)) (eval q k env' (fill is.length a)))
    (h' : SameR (Rel N is t) (eval p k env (fill N b)) (eval q k env' (fill is.length b))) {Q : V → V → Prop} {o : Op}
    (ok : ∀ v w v' w', Rel N is s v w → Rel N is t v' w' → SameR Q (apply o [v, v']) (apply o [w, w'])) :
    SameR Q (eval p (k + 1) env (fill N (.op o [a, b]))) (eval q (k + 1) env' (fill is.length (.op o [a, b]))) := by
  simp only [fill, fills, evalAt, evalStep, evals_cons]
  refine SameR.bind (P := RelAll N is [s, t]) (h.bind fun v w r => ?_) ?_
  · refine SameR.bind (P := RelAll N is [t]) (h'.bind fun v' w' r' => ⟨v', w', [], [], rfl, rfl, r', rfl, rfl⟩) ?_
    exact fun vs ws rs => ⟨v, w, vs, ws, rfl, rfl, r, rs⟩
  · rintro _ _ ⟨v, w, _, _, rfl, rfl, r, v', w', _, _, rfl, rfl, r', rfl, rfl⟩
    exact ok _ _ _ _ r r'

private theorem enum_at {vs ws} : ∀ {m i : Nat},
    RelAt N is (List.replicate m []) i vs ws → i < m ∧ vs = [] ∧ ws = []
  | 0, _, h => by cases h
  | _ + 1, 0, h => ⟨Nat.zero_lt_succ _, h⟩
  | m + 1, i + 1, h => by
    have r := enum_at (m := m) (i := i) h
    exact ⟨Nat.succ_lt_succ r.1, r.2⟩

private theorem enum_key {m v w} (h : Rel N is (.data (List.replicate m [])) v w) :
    ∃ i, i < m ∧ v = @atomV atomElems i ∧ w = @atomV atomElems i := by
  obtain ⟨i, vs, ws, rfl, rfl, r⟩ := h
  obtain ⟨hi, rfl, rfl⟩ := enum_at r
  exact ⟨i, hi, rfl, rfl⟩

/-- Unlike the general expression check, shape inference handles
only reads that succeed on related environments. -/
theorem inf_values (W : Win N is) : ∀ {n Γ e s}, inf n Γ e = some s →
    ∀ k, n ≤ k → ∀ env env', RelAll N is Γ env env' →
      ∃ v w, eval p k env (fill N e) = .ok v ∧ eval q k env' (fill is.length e) = .ok w ∧ Rel N is s v w
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, e, s, h => by
    intro k le env env' R
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have le : n ≤ k := by omega
    unfold inf at h
    split at h
    · obtain ⟨v, w, a, b, r⟩ := relAll_nth R h
      simp only [fill, evalAt, evalStep, evLocal, a, b]
      exact ⟨v, w, rfl, rfl, r⟩
    · rename_i i e
      split at h <;> try cases h
      rename_i row e1
      obtain ⟨_, _, a, b, t, vs, ws, rfl, rfl, r⟩ := inf_values W e1 k le env env' R
      obtain ⟨x, y, left, right, rel⟩ := relAll_nth (relAt_one r) h
      refine ⟨x, y, ?_, ?_, rel⟩
      · change (evals (eval p k env) [fill N e]).bind (apply (.proj i)) = _
        rw [evals_cons, a]
        change apply (.proj i) [.con t vs] = _
        simp only [apply, opProj, left]
      · change (evals (eval q k env') [fill is.length e]).bind (apply (.proj i)) = _
        rw [evals_cons, b]
        change apply (.proj i) [.con t ws] = _
        simp only [apply, opProj, right]
    · rename_i m x
      have lookup : ∀ {z : Prog} {M env v key}, eval z k env (fill M m) = .ok v →
          eval z k env (fill M x) = .ok key →
          eval z (k+1) env (fill M (.op .get [m,x])) = apply .get [v,key] := by
        intro z M env v key table index
        change (evals (eval z k env) [fill M m, fill M x]).bind (apply .get) = _
        rw [evals_cons, table, evals_cons, index]
        rfl
      split at h <;> try cases h
      · rename_i t e1 e2
        obtain ⟨_, _, a, b, r⟩ := inf_values W e1 k le env env' R
        obtain ⟨f, g, rfl, rfl, pairs⟩ := table_of_entry h r
        obtain ⟨_, _, l, u, j, i, at_, rfl, rfl⟩ := inf_values W e2 k le env env' R
        have hi := W.small i (List.mem_of_getElem? at_)
        have hj := (List.getElem?_eq_some_iff.mp at_).1
        rw [lookup a l, lookup b u]
        simp only [apply, opListWith, tab_from, find_tab (Nat.zero_le i) (by omega : i < 0 + N),
          find_tab (Nat.zero_le j) (by omega : j < 0 + is.length)]
        exact ⟨_, _, rfl, rfl, pairs j i at_⟩
      · split at h <;> cases h
        rename_i size key _ _ _ _
        have keyShape : key.same (.data (List.replicate size [])) = true := by assumption
        have e2 : inf n Γ x = some key := by assumption
        have e1 : inf n Γ m = some (.keyed size s) := by assumption
        rw [same_sh (s := key) keyShape] at e2
        obtain ⟨_, _, a, b, f, g, rfl, rfl, r⟩ := inf_values W e1 k le env env' R
        obtain ⟨_, _, l, u, pair⟩ := inf_values W e2 k le env env' R
        obtain ⟨i, hi, rfl, rfl⟩ := enum_key pair
        rw [lookup a l, lookup b u]
        simp only [apply, opListWith, tab_from, @find_tab atomElems _ i size 0 (Nat.zero_le i) (by omega)]
        exact ⟨_, _, rfl, rfl, r i hi⟩
    · cases h

theorem inf_rel (W : Win N is) {n Γ e s} (h : inf n Γ e = some s) : Agree N is p q Γ n e s := by
  intro k le env env' R
  obtain ⟨v, w, a, b, r⟩ := inf_values (p := p) (q := q) W h k le env env' R
  rw [a, b]
  exact r

theorem one (a : Core) (s : Sh) {k env env'} (h : SameR (Rel N is s) (eval p k env (fill N a)) (eval q k env' (fill is.length a)))
    {Q : V → V → Prop} {o : Op} (ok : ∀ v w, Rel N is s v w → SameR Q (apply o [v]) (apply o [w])) :
    SameR Q (eval p (k + 1) env (fill N (.op o [a]))) (eval q (k + 1) env' (fill is.length (.op o [a]))) := by
  simp only [fill, fills, evalAt, evalStep, evals_cons]
  refine SameR.bind (P := RelAll N is [s]) (h.bind fun v w r => ⟨v, w, [], [], rfl, rfl, r, rfl, rfl⟩) ?_
  rintro _ _ ⟨v, w, _, _, rfl, rfl, r, rfl, rfl⟩
  exact ok _ _ r

theorem same_eq {v w v' w' : V} (h : v = v' ↔ w = w') : v.same v' = w.same w' := by
  rw [Bool.eq_iff_iff, same_iff, same_iff]
  exact h

theorem member_still {n s x} (o : Sh.whole s = true) (m : Member n s x) : s.still x = true :=
  (rel_still m.1 o (m.2 n (Nat.le_refl _))).1

theorem fixed_mem (W : Win N is) {s : Sh} {xs ys : List V} (o : s.whole = true)
    (a : ∀ x ∈ xs, Member N s x) (b : ∀ y ∈ ys, Member is.length s y)
    (h : ∀ x y, Rel N is s x y → (x ∈ xs ↔ y ∈ ys)) : ∀ x, x ∈ xs ↔ x ∈ ys :=
  fun x => ⟨fun m => (h x x (still_rel W (member_still o (a x m)))).mp m,
    fun m => (h x x (still_rel W (member_still o (b x m)))).mpr m⟩

private theorem comparable_eq {N is} (W : Win N is) :
    ∀ {s : Sh} {x y x' y'}, s.comparable = true → Rel N is s x y → Rel N is s x' y' →
      (x = x' ↔ y = y')
  | .keyed m s, _, _, _, _, c, r, r' => by
    obtain ⟨f, g, rfl, rfl, h⟩ := r
    obtain ⟨f', g', rfl, rfl, h'⟩ := r'
    rw [V.list.injEq, V.list.injEq, @tab_eq_iff atomElems, @tab_eq_iff atomElems]
    exact forall_congr' fun i => forall_congr' fun hi =>
      comparable_eq W (s := s) c (h i hi) (h' i hi)
  | .bool, _, _, _, _, c, r, r' | .atom, _, _, _, _, c, r, r'
  | .range .., _, _, _, _, c, r, r' | .data _, _, _, _, _, c, r, r' => rel_eq W c r r'
  | .set s, _, _, _, _, c, r, r' => by
    have eq : ∀ {v w}, Rel N is (.set s) v w → v = w := by
      rintro _ _ ⟨xs, ys, rfl, rfl, vx, vy, m⟩
      exact congrArg V.list (ascending_ext (vx.ordered c) (vy.ordered c) (fixed_mem W c vx.2 vy.2 m))
    rw [eq r, eq r']
  | .ordered .., _, _, _, _, c, _, _ | .covered _, _, _, _, _, c, _, _
  | .table _, _, _, _, _, c, _, _ => by cases c

/-- Equal total maps agree on every restriction. If they differ, keep
one differing row. No view is assumed to exist for malformed values. -/
theorem compare_tables {N : Nat} {s : Sh} (comp : s.comparable = true) (x y : V) :
    ∃ ids : List Nat, (ids.length ≤ (if x.same y then 0 else 1) ∧ ∀ i ∈ ids, i < N) ∧
      ∀ is, Win N is → (∀ i ∈ ids, i ∈ is) → ∀ u v,
        Rel N is (.table s) x u → Rel N is (.table s) y v → x.same y = u.same v := by
  have support : ∃ ids : List Nat, (ids.length ≤ (if x.same y then 0 else 1) ∧ ∀ i ∈ ids, i < N) ∧
      ∀ f g, x = .list (tab N f) → y = .list (tab N g) → (∀ i ∈ ids, f i = g i) → x = y := by
    by_cases eq : x = y
    · exact ⟨[], ⟨Nat.zero_le _, by simp⟩, fun _ _ _ _ _ => eq⟩
    by_cases maps : ∃ f g, x = .list (tab N f) ∧ y = .list (tab N g)
    · obtain ⟨f, g, rfl, rfl⟩ := maps
      have diff : ∃ i, i < N ∧ f i ≠ g i := by
        apply Classical.byContradiction
        intro h
        exact eq (congrArg V.list (tab_eq_iff.mpr fun i hi =>
          Classical.byContradiction fun ne => h ⟨i, hi, ne⟩))
      obtain ⟨i, hi, diff⟩ := diff
      refine ⟨[i], ⟨by simp [same_iff, eq], by simpa using hi⟩, fun a b e d h => ?_⟩
      exact (diff ((tab_inj (V.list.inj e) i hi).trans
        ((h i (by simp)).trans (tab_inj (V.list.inj d) i hi).symm))).elim
    · exact ⟨[], ⟨Nat.zero_le _, by simp⟩, fun f g a b _ => (maps ⟨f, g, a, b⟩).elim⟩
  obtain ⟨ids, size, use⟩ := support
  refine ⟨ids, size, ?_⟩
  rintro is W sub _ _ ⟨f, a, rfl, rfl, r⟩ ⟨g, b, rfl, rfl, t⟩
  refine same_eq ⟨fun eq => congrArg V.list (tab_eq_iff.mpr ?_), fun eq => use f g rfl rfl ?_⟩
  · intro j hj
    have at_ := List.getElem?_eq_getElem hj
    exact (comparable_eq W comp (r _ _ at_) (t _ _ at_)).mp
      (tab_inj (V.list.inj eq) _ (W.small _ (List.mem_of_getElem? at_)))
  · intro i hi
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp (sub i hi)
    exact (comparable_eq W comp (r _ _ at_) (t _ _ at_)).mpr
      (tab_inj (V.list.inj eq) j (List.getElem?_eq_some_iff.mp at_).1)

theorem mem_same {v w : V} {xs ys} (h : v ∈ xs ↔ w ∈ ys) : mem v xs = mem w ys := by
  rw [Bool.eq_iff_iff, mem_iff, mem_iff]
  exact h

private theorem ValidSet.filter {k s xs} (h : ValidSet k s xs) (p : V → Bool) :
    ValidSet k s (xs.filter p) :=
  ⟨fun e => ⟨ascending_filter p (h.1 e).1, fun v m => (h.1 e).2 v (List.mem_filter.mp m).1⟩,
   fun v m => h.2 v (List.mem_filter.mp m).1, fun e => ascending_filter p (h.ordered e)⟩

/-- Intersection and difference both keep elements according to membership
in the second set. Membership agrees at every retained element. -/
theorem filter_rel (test : Bool → Bool) {s v w v' w'}
    (a : Rel N is (.set s) v w) (b : Rel N is (.set s) v' w') :
    SameR (Rel N is (.set s))
      (opLists (fun xs ys => .ok (.list (xs.filter fun x => test (mem x ys)))) [v, v'])
      (opLists (fun xs ys => .ok (.list (xs.filter fun x => test (mem x ys)))) [w, w']) := by
  obtain ⟨xs, ys, rfl, rfl, vx, vy, r⟩ := a
  obtain ⟨xs', ys', rfl, rfl, _, _, r'⟩ := b
  refine ⟨_, _, rfl, rfl, ValidSet.filter vx _, ValidSet.filter vy _, fun x y e => ?_⟩
  rw [List.mem_filter, List.mem_filter, r x y e, mem_same (r' x y e)]

/-- The map that gives each atom `v`. -/
theorem const_map {p : Prog} {M k env v} (h : 5 ≤ k) :
    eval p k env (.op .toMap [.collect (.lit (.list (atoms M))) (.list [.con 0 [.var 0, .lit v]])]) =
      .ok (.list (tab M fun _ => v)) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have body : ∀ i, eval p (k + 3) (atomV i :: env) (.list [.con 0 [.var 0, .lit v]]) =
      .ok (.list [pairOf (atomV i) v]) := fun _ => rfl
  have inner : eval p (k + 4) env (.collect (.lit (.list (atoms M))) (.list [.con 0 [.var 0, .lit v]])) =
      .ok (.list (tab M fun _ => v)) := by
    change (gather (fun x => eval p (k + 3) (x :: env) (.list [.con 0 [.var 0, .lit v]])) (atoms M)).bind _ = _
    rw [atoms_range, gather_tab body, tab_from]
    rfl
  change (evals (eval p (k + 4) env) [_]).bind (apply .toMap) = _
  rw [evals_cons, inner]
  change (buildMap _).bind _ = _
  rw [tab_from, buildMap_tab]
  rfl

theorem distinct_values : ∀ {xs}, Ascending xs → xs.Nodup
  | [], _ => .nil
  | v :: vs, h => by
    refine List.nodup_cons.mpr ⟨fun m => ?_, distinct_values h.2⟩
    have := h.1 v m
    rw [cmp_eq.mpr rfl] at this
    cases this

private theorem member_lists (W : Win N is) {s : Sh} (f : s.flat = true) : ∀ {es : List Core} {vs ws},
    RelAll N is (es.map fun _ => s) vs ws → (∀ x ∈ vs, Member N s x) ∧ (∀ y ∈ ws, Member is.length s y)
  | [], _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp
  | _ :: es, _, _, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, r, rest⟩ := h
    obtain ⟨a, b⟩ := member_lists W f (es := es) rest
    obtain ⟨l, r⟩ := member_view W f r
    exact ⟨List.forall_mem_cons.mpr ⟨l, a⟩, List.forall_mem_cons.mpr ⟨r, b⟩⟩

private theorem normalized {k s xs} (h : s = Sh.atom → ∀ v ∈ xs, v ∈ atoms k)
    (members : ∀ x ∈ xs, Member k s x) : ValidSet k s (toSet xs) :=
  ⟨fun e => ⟨toSet_ascending xs, fun v m => h e v (mem_toSet.mp m)⟩,
   fun x m => members x (mem_toSet.mp m), fun _ => toSet_ascending _⟩

private theorem valid_union {k s xs ys} (a : ValidSet k s xs) (b : ValidSet k s ys) :
    ValidSet k s (toSet (xs ++ ys)) :=
  normalized (fun e v m => (List.mem_append.mp m).elim ((a.1 e).2 v) ((b.1 e).2 v))
    (fun v m => (List.mem_append.mp m).elim (a.2 v) (b.2 v))

private theorem arithmetic_rel {op l u x y p q lo hi a b} (sign : Bool) (width : Nat)
    (h : arithmeticHint op l u x y = some (.range p q)) (limits : lo ≤ p ∧ q ≤ hi)
    (left : a ∈ rangeEntries l u) (right : b ∈ rangeEntries x y) :
    SameR (Rel N is (.range lo hi)) (apply (.arith op sign width) [a, b]) (apply (.arith op sign width) [a, b]) := by
  simp only [rangeEntries, rangeSet, ite_true, List.mem_map, List.mem_range] at left right
  obtain ⟨i, hi', rfl⟩ := left
  obtain ⟨j, hj, rfl⟩ := right
  have checked : ∀ z : Int, lo ≤ z → z ≤ hi →
      SameR (Rel N is (.range lo hi)) (fit sign width z) (fit sign width z) := by
    intro z hl hu
    unfold fit
    split
    · refine ⟨rfl, ?_⟩
      simp only [rangeEntries, rangeSet, ite_true, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
      exact ⟨(z - lo).toNat, by omega, by congr 1; omega⟩
    · trivial
  cases op <;> cases h
  all_goals
    simp only [apply, opInts, arith, raw, Int.ofNat_eq_natCast]
    apply checked <;> omega

private theorem fixed_read (W : Win N is) {s : Sh} (x : V) :
    ∀ {rows : List V}, rows.all (fixedEntry s) = true →
      SameR (Rel N is s) (orFault (find x rows)) (orFault (find x rows))
  | [], _ => trivial
  | entry :: rows, h => by
    rw [List.all_cons] at h
    obtain ⟨e, t⟩ := Bool.and_eq_true_iff.mp h
    unfold fixedEntry at e
    split at e <;> try cases e
    rename_i key v
    rw [show V.con 0 [key, v] = pairOf key v from rfl, find_cons]
    split
    · exact still_rel W e
    · exact fixed_read W x t

private theorem literal_read (p : Prog) (M k : Nat) (env : List V) (rows : List V) (key : Core) :
    eval p (k + 2) env (fill M (.op .get [.lit (.list rows), key])) =
      (eval p (k + 1) env (fill M key)).bind fun x => orFault (find x rows) := by
  rw [evalAt]
  simp only [fill, fills, evalStep, evals_cons, eval]
  cases (interp p (k + 1)).ev env (fill M key) <;> rfl

theorem chkOp_rel {fs} (W : Win N is) {n Γ o es S} (h : chkOp (chk fs n Γ) (inf n Γ) (Nat.ble 4 n) o es S = true)
    (ih : ∀ {e s}, chk fs n Γ e s = true → Agree N is p q Γ n e s) : Agree N is p q Γ (n + 1) (.op o es) S := by
  intro k le env env' R
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have le : n ≤ k := by omega
  have see : ∀ {e s}, chk fs n Γ e s = true → _ := fun h => ih h k le env env' R
  have say : ∀ {e s}, inf n Γ e = some s → SameR (Rel N is s) (eval p k env (fill N e)) (eval q k env' (fill is.length e)) :=
    fun h => inf_rel W h k le env env' R
  have equal : ∀ {a b}, chkEq (chk fs n Γ) (inf n Γ) a b = true → ∃ s : Sh, s.comparable = true ∧
      SameR (Rel N is s) (eval p k env (fill N a)) (eval q k env' (fill is.length a)) ∧
      SameR (Rel N is s) (eval p k env (fill N b)) (eval q k env' (fill is.length b)) := by
    intro a b h
    unfold chkEq at h
    split at h
    · rename_i s e
      have h := Bool.and_eq_true_iff.mp h
      exact ⟨s, h.1, say e, see h.2⟩
    · split at h
      · rename_i s e
        have h := Bool.and_eq_true_iff.mp h
        exact ⟨s, h.1, see h.2, say e⟩
      · have h := Bool.and_eq_true_iff.mp h
        exact ⟨.bool, rfl, see h.1, see h.2⟩
  unfold chkOp at h
  split at h
  · rename_i m x y s
    simp only [Bool.and_eq_true] at h
    simp only [fill, fills, evalAt, evalStep, evals_cons]
    refine SameR.bind (P := RelAll N is [.table s, .atom, s]) ((see h.1).bind fun v w r => ?_) ?_
    · refine SameR.bind (P := RelAll N is [.atom, s]) ((see h.2.1).bind fun v w r => ?_) ?_
      · refine SameR.bind (P := RelAll N is [s]) ((see h.2.2).bind fun v w r => ⟨v, w, [], [], rfl, rfl, r, rfl, rfl⟩) ?_
        exact fun vs ws rs => ⟨v, w, vs, ws, rfl, rfl, r, rs⟩
      · exact fun vs ws rs => ⟨v, w, vs, ws, rfl, rfl, r, rs⟩
    · rintro _ _ ⟨_, _, _, _, rfl, rfl, r, _, _, _, _, rfl, rfl, r', v, w, _, _, rfl, rfl, r'', rfl, rfl⟩
      obtain ⟨f, g, rfl, rfl, r⟩ := r
      obtain ⟨j, i, at_, rfl, rfl⟩ := r'
      have hi := W.small i (List.mem_of_getElem? at_)
      have hj := (List.getElem?_eq_some_iff.mp at_).1
      simp only [apply, opPut, tab_from, put_tab (Nat.zero_le i) (by omega : i < 0 + N),
        put_tab (Nat.zero_le j) (by omega : j < 0 + is.length)]
      refine ⟨upd f i v, upd g j w, by rw [tab_from], by rw [tab_from], fun j' i' e => ?_⟩
      unfold upd
      by_cases c : i' = i
      · subst c
        have := W.unique e at_
        subst this
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact r''
      · have : j' ≠ j := fun c' => c (by subst c'; exact Option.some.inj (e.symm.trans at_))
        rw [ite_eq_right c, ite_eq_right this]
        exact r j' i' e
  · rename_i m x y size s
    let key := Sh.data (List.replicate size [])
    simp only [Bool.and_eq_true] at h
    simp only [fill, fills, evalAt, evalStep, evals_cons]
    refine SameR.bind (P := RelAll N is [.keyed size s, key, s]) ((see h.1).bind fun v w r => ?_) ?_
    · refine SameR.bind (P := RelAll N is [key, s]) ((see h.2.1).bind fun v w r => ?_) ?_
      · refine SameR.bind (P := RelAll N is [s]) ((see h.2.2).bind fun v w r => ⟨v, w, [], [], rfl, rfl, r, rfl, rfl⟩) ?_
        exact fun vs ws rs => ⟨v, w, vs, ws, rfl, rfl, r, rs⟩
      · exact fun vs ws rs => ⟨v, w, vs, ws, rfl, rfl, r, rs⟩
    · rintro _ _ ⟨_, _, _, _, rfl, rfl, r, _, _, _, _, rfl, rfl, r', v, w, _, _, rfl, rfl, r'', rfl, rfl⟩
      obtain ⟨f, g, rfl, rfl, r⟩ := r
      obtain ⟨i, hi, rfl, rfl⟩ := enum_key r'
      simp only [apply, opPut, tab_from, @put_tab atomElems _ i _ size 0 (Nat.zero_le i) (by omega)]
      refine ⟨upd f i v, upd g i w, by rw [@tab_from atomElems], by rw [@tab_from atomElems], fun j hj => ?_⟩
      unfold upd
      split <;> first | exact r'' | exact r j hj
  · rename_i a b s
    have h := Bool.and_eq_true_iff.mp h
    refine two a b _ _ (see h.1) (see h.2) ?_
    rintro _ _ _ _ ⟨xs, ys, rfl, rfl, vx, vy, r⟩ ⟨xs', ys', rfl, rfl, vx', vy', r'⟩
    refine ⟨_, _, rfl, rfl, valid_union vx vx', valid_union vy vy', fun x y e => ?_⟩
    rw [mem_toSet, mem_toSet, List.mem_append, List.mem_append, r x y e, r' x y e]
  · rename_i a b s
    have h := Bool.and_eq_true_iff.mp h
    exact two a b _ _ (see h.1) (see h.2) fun _ _ _ _ x y => filter_rel id x y
  · rename_i a b s
    have h := Bool.and_eq_true_iff.mp h
    exact two a b _ _ (see h.1) (see h.2) fun _ _ _ _ x y => filter_rel (!·) x y
  · rename_i a s
    refine one a _ (see h) ?_
    rintro _ _ ⟨xs, ys, rfl, rfl, vx, vy, r⟩
    exact ⟨_, _, rfl, rfl, normalized (fun e => (vx.1 e).2) vx.2, normalized (fun e => (vy.1 e).2) vy.2,
      fun x y e => by rw [mem_toSet, mem_toSet, r x y e]⟩
  · rename_i a
    split at h <;> try cases h
    have h := Bool.and_eq_true_iff.mp h
    refine one a _ (see h.2) ?_
    rintro _ _ ⟨xs, ys, rfl, rfl, vx, vy, r⟩
    have mem := fixed_mem W h.1 vx.2 vy.2 r
    have eq : xs.isEmpty = ys.isEmpty := by
      rw [Bool.eq_iff_iff]
      simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem]
    exact ⟨_, rfl, congrArg V.bool eq.symm⟩
  · rename_i a b
    split at h <;> try cases h
    simp only [Bool.and_eq_true] at h
    refine two a b _ _ (see h.2.1) (see h.2.2) ?_
    rintro _ _ _ _ ⟨xs, ys, rfl, rfl, vx, vy, r⟩ ⟨xs', ys', rfl, rfl, vx', vy', r'⟩
    have left := fixed_mem W h.1 vx.2 vy.2 r
    have right := fixed_mem W h.1 vx'.2 vy'.2 r'
    have eq : xs.all (mem · xs') = ys.all (mem · ys') := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, mem_iff, left, right]
    exact ⟨_, rfl, congrArg V.bool eq.symm⟩
  · rename_i a
    refine one a _ (see h) ?_
    rintro _ _ ⟨b, rfl, rfl⟩
    exact ⟨!b, rfl, rfl⟩
  · rename_i a b
    obtain ⟨s, f, x, y⟩ := equal h
    exact two a b _ _ x y fun v w v' w' r r' => ⟨v.same v', rfl, by rw [same_eq (comparable_eq W f r r')]⟩
  · rename_i a b
    obtain ⟨s, f, x, y⟩ := equal h
    exact two a b _ _ x y fun v w v' w' r r' => ⟨!v.same v', rfl, by rw [same_eq (comparable_eq W f r r')]⟩
  · rename_i op sign width a b lo hi
    split at h <;> try cases h
    split at h <;> try cases h
    rename_i hint
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine two a b _ _ (see h.2.1) (see h.2.2) ?_
    rintro v _ w _ ⟨rfl, mv⟩ ⟨rfl, mw⟩
    exact arithmetic_rel sign width hint h.1 mv mw
  · rename_i op a b
    split at h <;> try cases h
    obtain ⟨aok, bok⟩ := Bool.and_eq_true_iff.mp h
    refine two a b _ _ (see aok) (see bok) ?_
    rintro v _ w _ ⟨rfl, mv⟩ ⟨rfl, mw⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mw
    exact ⟨_, rfl, rfl⟩
  · rename_i a b
    have done : ∀ s, SameR (Rel N is s) (eval p k env (fill N a)) (eval q k env' (fill is.length a)) →
        SameR (Rel N is (.set s)) (eval p k env (fill N b)) (eval q k env' (fill is.length b)) →
        SameR (Rel N is .bool) (eval p (k + 1) env (fill N (.op .mem [a, b])))
          (eval q (k + 1) env' (fill is.length (.op .mem [a, b]))) := fun s x y => by
      refine two a b _ _ x y ?_
      rintro v w _ _ r ⟨xs, ys, rfl, rfl, _, _, r'⟩
      exact ⟨mem v xs, rfl, by rw [mem_same (r' v w r)]⟩
    unfold chkMem at h
    split at h
    · rename_i s e
      exact done s (say e) (see h)
    · split at h
      · rename_i s e
        exact done s (see h) (say e)
      · cases h
  · rename_i v s
    have h := Bool.and_eq_true_iff.mp h
    have deep := Nat.ble_eq.mp h.1
    simp only [fill, fills]
    rw [const_map (by omega), const_map (by omega)]
    exact ⟨_, _, rfl, rfl, fun _ _ _ => still_rel W h.2⟩
  · rename_i keys v size s
    simp only [Bool.and_eq_true, same_iff] at h
    have deep := Nat.ble_eq.mp h.1
    simp only [fill, fills, h.2.1]
    rw [@const_map atomElems p size (k+1) env v (by omega),
      @const_map atomElems q size (k+1) env' v (by omega)]
    exact ⟨_, _, rfl, rfl, fun _ _ => still_rel W h.2.2⟩
  · rename_i rows key s
    split at h <;> try cases h
    rename_i t info
    simp only [Bool.and_eq_true] at h
    have keyRel := say info
    cases k with
    | zero => trivial
    | succ k =>
      rw [literal_read, literal_read]
      refine keyRel.bind fun x y r => ?_
      have xx := still_rel W (s := t) (rel_still h.1.1 h.1.2 r).1
      have same : y = x := (rel_eq W h.1.1 r xx).mp rfl
      subst y
      exact fixed_read W x h.2
  · cases h

theorem ite_rel {c a b : Core} {S k env env'}
    (rc : SameR (Rel N is .bool) (eval p k env (fill N c)) (eval q k env' (fill is.length c)))
    (ra : SameR (Rel N is S) (eval p k env (fill N a)) (eval q k env' (fill is.length a)))
    (rb : SameR (Rel N is S) (eval p k env (fill N b)) (eval q k env' (fill is.length b))) :
    SameR (Rel N is S) (eval p (k + 1) env (fill N (.ite c a b))) (eval q (k + 1) env' (fill is.length (.ite c a b))) := by
  simp only [fill, evalAt, evalStep]
  change SameR _ (onBool (eval p k env (fill N c)) _ _ _ _) (onBool (eval q k env' (fill is.length c)) _ _ _ _)
  generalize eval p k env (fill N c) = r at rc ⊢
  generalize eval q k env' (fill is.length c) = r' at rc ⊢
  cases r <;> cases r' <;> try exact rc.elim
  · obtain ⟨b, rfl, rfl⟩ := rc
    cases b
    · exact rb
    · exact ra
  · trivial
  · trivial

theorem enum_empty : ∀ {rows : List (List Sh)} {t vs ws}, rows.all List.isEmpty = true →
    RelAt N is rows t vs ws → vs = [] ∧ ws = []
  | [], _, _, _, _, r => r.elim
  | [] :: _, 0, _, _, _, r => r
  | (_ :: _) :: _, 0, _, _, h, _ => by cases h
  | _ :: rows, t + 1, _, _, h, r => enum_empty (rows := rows) (t := t) (Bool.and_eq_true_iff.mp h).2 r

/-- The continuation of `evMatch`, including the gap if no arm applies. -/
def runArm (ev : Eval) (env : List V) (t : Nat) (arms : List (Pat × Option Core × Core)) : Res V :=
  (select ev (.con t []) env arms).bind fun
    | some (locals, b) => ev locals b
    | none => bad "match"

/-- Related enum values have the same tag. The evaluator takes the first matching arm on both sides. -/
theorem arms_rel {c : Core → Sh → Bool} {ev ev' : Eval} {env env' S}
    (see : ∀ {b}, c b S = true → SameR (Rel N is S) (ev env (fill N b)) (ev' env' (fill is.length b))) (t : Nat) :
    ∀ {arms}, arms.all (chkArm c S) = true →
      SameR (Rel N is S) (runArm ev env t (fillArms N arms)) (runArm ev' env' t (fillArms is.length arms))
  | [], _ => trivial
  | a :: rest, h => by
    have h := Bool.and_eq_true_iff.mp h
    have ok := h.1
    unfold chkArm at ok
    split at ok
    · exact see ok
    · rename_i j _ _
      have tag (xs : List V) : matches_ patDepth (.con j []) (.con t []) xs =
          (if Nat.beq j t then some xs else none) := rfl
      by_cases eq : Nat.beq j t = true
      · simp only [runArm, fillArms, select, tag, eq, ite_true]
        exact see ok
      · simp only [runArm, fillArms, select, tag, eq]
        exact arms_rel see t (arms := rest) h.2
    · cases ok

private theorem atom_lists (W : Win N is) : ∀ {es : List Core} {vs ws},
    RelAll N is (es.map fun _ => .atom) vs ws →
    (∀ v ∈ vs, v ∈ atoms N) ∧ (∀ w ∈ ws, w ∈ atoms is.length)
  | [], _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp
  | _ :: es, _, _, h => by
    obtain ⟨_, _, vs, ws, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, rest⟩ := h
    obtain ⟨left, right⟩ := atom_lists W (es := es) rest
    have hi := W.small i (List.mem_of_getElem? at_)
    have hj := (List.getElem?_eq_some_iff.mp at_).1
    simp only [List.forall_mem_cons]
    exact ⟨⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, left⟩,
      ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, right⟩⟩

private theorem short_lists {es : List Core} {vs ws} {s : Sh}
    (h : (!(s.same .atom || s.whole) || Nat.ble es.length 1) = true) (r : RelAll N is (es.map fun _ => s) vs ws)
    (e : s = .atom ∨ s.whole = true) : Ascending vs ∧ Ascending ws := by
  match es with
  | [] => obtain ⟨rfl, rfl⟩ := r; simp [Ascending]
  | [_] => obtain ⟨_, _, _, _, rfl, rfl, _, rfl, rfl⟩ := r; simp [Ascending]
  | _ :: _ :: _ =>
    rcases e with rfl | fixed
    · cases h
    · rw [fixed, Bool.or_true] at h; cases h

/-- Collecting the bound variable in a singleton list emits the domain in
order. The surrounding `toSet`, when present, still runs separately. -/
private theorem collect_self {k : Nat} (p : Prog) (env : List V) (d : Core) (depth : 2 ≤ k) :
    eval p (k + 1) env (.collect d (.list [.var 0])) =
      (eval p k env d).bind fun
        | .list xs => .ok (.list xs)
        | _ => bad "domain" := by
  have body : ∀ x, eval p k (x :: env) (.list [.var 0]) = .ok (.list [x]) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact fun _ => rfl
  have emit : ∀ xs, gather (fun x => eval p k (x :: env) (.list [.var 0])) xs = .ok xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [gather, body, ih]; rfl
  change (elements (eval p k env d)).bind (fun vs =>
    (gather (fun v => eval p k (v :: env) (.list [.var 0])) vs).bind fun xs => .ok (V.list xs)) = _
  cases eval p k env d with
  | ok v =>
    cases v <;> try rfl
    simp only [elements, Res.bind, emit]
  | _ => rfl

theorem nth_fills {N f b} : ∀ {fs : List Core}, nth fs f = some b → nth (fills N fs) f = some (fill N b)
  | [], h => by cases h
  | e :: es, h => by
    cases f with
    | zero => cases h; rfl
    | succ f => exact nth_fills (fs := es) h

theorem infs_values {N is} {p q : Prog} (W : Win N is) {n Γ k env env'} (le : n ≤ k) (R : RelAll N is Γ env env') :
    ∀ {es ss}, infs (inf n Γ) es = some ss →
      ∃ vs ws, evals (eval p k env) (fills N es) = .ok vs ∧
        evals (eval q k env') (fills is.length es) = .ok ws ∧ RelAll N is ss vs ws
  | [], _, h => by cases h; exact ⟨[], [], rfl, rfl, rfl, rfl⟩
  | e :: es, ss, h => by
    unfold infs at h
    split at h <;> cases h
    rename_i e1 e2
    obtain ⟨v, w, a, b, r⟩ := inf_values (p := p) (q := q) W e1 k le env env' R
    obtain ⟨vs, ws, c, d, rs⟩ := infs_values (p := p) (q := q) W le R e2
    rw [fills, fills, evals_cons, evals_cons, a, b, c, d]
    exact ⟨_, _, rfl, rfl, v, w, vs, ws, rfl, rfl, r, rs⟩

theorem infs_rel {N is} {p q : Prog} (W : Win N is) {n Γ k env env'} (le : n ≤ k) (R : RelAll N is Γ env env')
    {es ss} (h : infs (inf n Γ) es = some ss) :
    SameR (RelAll N is ss) (evals (eval p k env) (fills N es)) (evals (eval q k env') (fills is.length es)) := by
  obtain ⟨vs, ws, a, b, r⟩ := infs_values (p := p) (q := q) W le R h
  rw [a, b]
  exact r

/-- Unfold one source call at the evaluator's own remaining fuel. Arguments
are evaluated in the caller, then reversed into a fresh local frame. -/
theorem eval_call {N : Nat} {fs f b k env es}
    (hp : p.funcs = fills N fs) (body : nth fs f = some b) :
    eval p (k + 1) env (fill N (.call f es)) =
      (evals (eval p k env) (fills N es)).bind fun vs => eval p k vs.reverse (fill N b) := by
  simp only [fill, evalAt, evalStep, evCall, hp, nth_fills body]
  congr 1
  funext vs
  rw [frame_eq, List.append_nil]
  rfl

/-! ## Computing one entry per fixed key -/

def rowResult (f : V → Res V) (x : V) : Res V :=
  (f x).bind fun v => .ok (.list [pairOf x v])

private def entryAt (f : V → Res V) (i : Nat) : V :=
  match f (@atomV atomElems i) with
  | .ok v => v
  | _ => default

theorem gather_row {f : V → Res V} {x xs v} (e : f x = .ok v) :
    gather (rowResult f) (x :: xs) =
      (gather (rowResult f) xs).bind fun vs => .ok (pairOf x v :: vs) := by
  simp only [gather, rowResult, e, Res.bind]
  cases gather (rowResult f) xs <;> rfl

/-- Stop on the same fault or gap, or produce two total tables with
related values at every key. The value of entryAt on errors is unused. -/
private theorem gather_fixed {s f g} : ∀ {m a : Nat},
    (∀ i, a ≤ i → i < a + m → SameR (Rel N is s) (f (@atomV atomElems i)) (g (@atomV atomElems i))) →
    SameR (fun xs ys => xs = @tabFrom atomElems a m (entryAt f) ∧
      ys = @tabFrom atomElems a m (entryAt g) ∧
      ∀ i, a ≤ i → i < a + m → Rel N is s (entryAt f i) (entryAt g i))
      (gather (rowResult f) ((List.range' a m).map (@atomV atomElems)))
      (gather (rowResult g) ((List.range' a m).map (@atomV atomElems)))
  | 0, a, _ => ⟨rfl, rfl, fun i _ _ => by omega⟩
  | m + 1, a, h => by
    rw [List.range'_succ, List.map_cons]
    have head := h a (Nat.le_refl _) (by omega)
    cases e : f (@atomV atomElems a) <;> cases e' : g (@atomV atomElems a) <;>
      rw [e, e'] at head <;> try exact head.elim
    · rw [gather_row e, gather_row e']
      refine (gather_fixed (m := m) (a := a+1) (s := s) (f := f) (g := g)
        (fun i _ _ => h i (by omega) (by omega))).bind ?_
      rintro _ _ ⟨rfl, rfl, rest⟩
      refine ⟨?_, ?_, fun i lo hi => ?_⟩
      · simp only [tabFrom, List.range'_succ, List.map_cons, entryAt, e]
      · simp only [tabFrom, List.range'_succ, List.map_cons, entryAt, e']
      · by_cases eq : i = a
        · subst i
          simp only [entryAt, e, e']
          exact head
        · exact rest i (by omega) (by omega)
    · simp only [gather, rowResult, e, e', Res.bind]; trivial
    · simp only [gather, rowResult, e, e', Res.bind]; trivial

def finishTable (xs : List V) : Res V :=
  (buildMap xs).bind fun vs => .ok (.list vs)

theorem eval_table {p : Prog} {m k env e} :
    eval p (k + 5) env (.op .toMap [.collect (.lit (.list (atoms m))) (.list [.con 0 [.var 0, e]])]) =
      (gather (rowResult fun x => eval p (k + 1) (x :: env) e) (atoms m)).bind finishTable := by
  have body : (fun x => eval p (k + 3) (x :: env) (.list [.con 0 [.var 0, e]])) =
      rowResult (fun x => eval p (k + 1) (x :: env) e) := by
    funext x
    have pair : eval p (k + 2) (x :: env) (.con 0 [.var 0, e]) =
        (eval p (k + 1) (x :: env) e).bind fun v => .ok (pairOf x v) := by
      change (evals (eval p (k + 1) (x :: env)) [.var 0, e]).bind (fun vs => .ok (V.con 0 vs)) = _
      rw [evals_cons, evals_cons]
      cases eval p (k + 1) (x :: env) e <;> rfl
    change (evals (eval p (k + 2) (x :: env)) [.con 0 [.var 0, e]]).bind (fun vs => .ok (V.list vs)) = _
    rw [evals_cons, pair, rowResult]
    cases eval p (k + 1) (x :: env) e <;> rfl
  have step : eval p (k + 4) env (.collect (.lit (.list (atoms m))) (.list [.con 0 [.var 0, e]])) =
      (gather (rowResult fun x => eval p (k + 1) (x :: env) e) (atoms m)).bind fun xs => .ok (.list xs) := by
    rw [← body]
    rfl
  change (evals (eval p (k + 4) env) [_]).bind (apply .toMap) = _
  rw [evals_cons, step]
  cases gather (rowResult fun x => eval p (k + 1) (x :: env) e) (atoms m) <;> rfl

private theorem enum_member : ∀ {m i}, i < m →
    Rel N is (.data (List.replicate m [])) (@atomV atomElems i) (@atomV atomElems i)
  | m, i, h => by
    refine ⟨i, [], [], rfl, rfl, relAt_nth (row := []) ?_ ⟨rfl, rfl⟩⟩
    induction i generalizing m with
    | zero => cases m <;> first | rfl | omega
    | succ i ih =>
      cases m with
      | zero => omega
      | succ m => exact ih m (by omega)

private theorem fixed_map_rel {n m Γ e s}
    (body : Agree N is p q (.data (List.replicate m []) :: Γ) (n + 1) e s) :
    Agree N is p q Γ (n + 5)
      (.op .toMap [.collect (.lit (.list (@atoms atomElems m))) (.list [.con 0 [.var 0, e]])]) (.keyed m s) := by
  intro k le env env' r
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  simp only [fill, fills]
  rw [@eval_table atomElems, @eval_table atomElems, @atoms_range atomElems]
  refine (gather_fixed (N := N) (is := is) (m := m) (a := 0) (s := s)
    (f := fun x => eval p (k + 1) (x :: env) (fill N e))
    (g := fun x => eval q (k + 1) (x :: env') (fill is.length e)) ?_).bind ?_
  · intro i _ hi
    exact body _ (by omega) _ _ ⟨_, _, _, _, rfl, rfl, enum_member (by omega), r⟩
  · rintro _ _ ⟨rfl, rfl, rows⟩
    simp only [finishTable, buildMap_tab, Res.bind]
    exact ⟨_, _, by rw [@tab_from atomElems], by rw [@tab_from atomElems],
      fun i hi => rows i (Nat.zero_le _) (by omega)⟩

theorem population_rel (W : Win N is) :
    Rel N is (.set .atom) (.list (atoms N)) (.list (atoms is.length)) := by
  have valid : ∀ M, ValidSet M .atom (atoms M) := by
    intro M
    refine ⟨fun _ => ⟨ascending_atoms _, fun _ m => m⟩, fun v m => ⟨rfl, fun n le => ?_⟩, fun h => by cases h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
    have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) le
    exact ⟨i, i, List.getElem?_range lt, rfl, rfl⟩
  refine ⟨_, _, rfl, rfl, valid _, valid _, ?_⟩
  rintro _ _ ⟨j, i, at_, rfl, rfl⟩
  exact iff_of_true (List.mem_map.mpr ⟨i, List.mem_range.mpr (W.small i (List.mem_of_getElem? at_)), rfl⟩)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1, rfl⟩)

private theorem chk_rel_of {fs} (W : Win N is) (funcs : fs ≠ [] → p.funcs = fills N fs ∧ q.funcs = fills is.length fs) : ∀ {n Γ e S}, chk fs n Γ e S = true → Agree N is p q Γ n e S
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, e, S, h => by
    unfold chk at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · split at h
      · rename_i s e1
        intro k le env env' R
        exact (inf_rel W e1 k le env env' R).mono fun _ _ => accepted_rel h
      · cases h
    have ih : ∀ {e s}, chk fs n Γ e s = true → Agree N is p q Γ n e s := chk_rel_of W funcs
    split at h
    case h_7 => exact chkOp_rel W h ih
    case h_5 es _ =>
      split at h <;> try cases h
      rename_i m s
      have h := Bool.and_eq_true_iff.mp h
      intro k le env env' R
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have see := fun e he => chk_rel_of W funcs (List.all_eq_true.mp h.2 e he) k
        (by omega) env env' R
      have run : ∀ (M : Nat) prog env, eval prog (k + 2) env (fill M (.op .toSet [.list es])) =
          (evals (fun e => eval prog k env (fill M e)) es).bind fun xs => .ok (.list (toSet xs)) := by
        intro M prog env
        have inner : (interp prog (k + 1)).ev env (.list (fills M es)) =
            (evals (fun e => eval prog k env (fill M e)) es).bind (fun vs => .ok (.list vs)) := by
          rw [← evals_fills]
          rfl
        simp only [fill, fills, evalAt, evalStep, evals_cons, inner]
        cases evals (fun e => eval prog k env (fill M e)) es <;> rfl
      rw [run, run]
      refine (evals_each see).bind fun vs ws r => ?_
      obtain ⟨vx, vy⟩ := member_lists W h.1 r
      refine ⟨_, _, rfl, rfl, normalized ?_ vx, normalized ?_ vy, fun x y e => ?_⟩
      · rintro rfl; exact (atom_lists W r).1
      · rintro rfl; exact (atom_lists W r).2
      · rw [mem_toSet, mem_toSet, relAll_mem W h.1 r x y e]
    case h_6 keys body =>
      split at h <;> try cases h
      obtain ⟨e, ok⟩ := Bool.and_eq_true_iff.mp h
      rw [same_iff.mp e]
      exact fixed_map_rel (chk_rel_of W funcs ok)
    all_goals
      intro k le env env' R
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have see : ∀ {e s}, chk fs n Γ e s = true → _ := fun h => ih h k (Nat.le_of_succ_le_succ le) env env' R
    · exact still_rel W h
    · split at h <;> try cases h
      split at h <;> try cases h
      simp only [fill, evalAt, evalStep, evals_fills]
      refine (evals_rel (fun e _ s h => see h) h).bind fun vs ws r => ?_
      exact ⟨_, vs, ws, rfl, rfl, relAt_nth (by assumption) r⟩
    · split at h <;> try cases h
      rename_i es _ s
      have h := Bool.and_eq_true_iff.mp h
      simp only [fill, evalAt, evalStep, evals_fills]
      have items := Bool.and_eq_true_iff.mp h.2
      refine (evals_each fun e he => see (List.all_eq_true.mp items.1 e he)).bind fun vs ws r => ?_
      obtain ⟨vx, vy⟩ := member_lists W h.1 r
      refine ⟨vs, ws, rfl, rfl, ⟨?_, vx, fun t => (short_lists items.2 r (.inr t)).1⟩,
        ⟨?_, vy, fun t => (short_lists items.2 r (.inr t)).2⟩, relAll_mem W h.1 r⟩
      · rintro rfl; exact ⟨(short_lists items.2 r (.inl rfl)).1, (atom_lists W r).1⟩
      · rintro rfl; exact ⟨(short_lists items.2 r (.inl rfl)).2, (atom_lists W r).2⟩
    · simp only [Bool.and_eq_true] at h
      exact ite_rel (see h.1) (see h.2.1) (see h.2.2)
    · split at h <;> try cases h
      have h := Bool.and_eq_true_iff.mp h
      have depth := Nat.le_trans (Nat.le_of_ble_eq_true h.1) (Nat.le_of_succ_le_succ le)
      simp only [fill, fills, collect_self _ _ _ depth]
      refine (see h.2).bind fun v w r => ?_
      obtain ⟨xs, ys, rfl, rfl, rest⟩ := r
      exact ⟨xs, ys, rfl, rfl, rest⟩
    · split at h <;> try cases h
      rename_i rows info
      have h := Bool.and_eq_true_iff.mp h
      simp only [fill, evalAt, evalStep, evMatch]
      refine (inf_rel (p := p) (q := q) W info k (Nat.le_of_succ_le_succ le) env env' R).bind fun v w r => ?_
      obtain ⟨t, vs, ws, rfl, rfl, r⟩ := r
      obtain ⟨rfl, rfl⟩ := enum_empty h.1 r
      exact arms_rel (ev := eval p k) (ev' := eval q k) (env := env) (env' := env') (fun h => see h) t h.2
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b args body
      obtain ⟨hp, hq⟩ := funcs (by rintro rfl; cases body)
      rw [eval_call hp body, eval_call hq body]
      have le := Nat.le_of_succ_le_succ le
      refine (infs_rel (p := p) (q := q) W le R args).bind fun vs ws r => ?_
      exact chk_rel_of W funcs h k le _ _ (relAll_reverse r)
    · obtain rfl := same_sh h
      exact population_rel W
    · cases h

theorem chk_rel {fs} (W : Win N is) (hp : p.funcs = fills N fs) (hq : q.funcs = fills is.length fs)
    {n Γ e S} (h : chk fs n Γ e S = true) : Agree N is p q Γ n e S :=
  chk_rel_of W (fun _ => ⟨hp, hq⟩) h

/-- A check with no function definitions cannot take the call rule. -/
theorem simple_rel (W : Win N is) {n Γ e S} (h : chk [] n Γ e S = true) : Agree N is p q Γ n e S :=
  chk_rel_of W (fun ne => (ne rfl).elim) h
end

end F0.V11.Family
