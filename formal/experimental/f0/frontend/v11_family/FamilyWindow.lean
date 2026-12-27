import FamilyAvailable
import FamilyRanges
import FamilyTotal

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

/-! ## Choices that do not vary with the population -/

mutual
def fieldShapes : Sh → List Sh
  | .data rs => .data rs :: rowShapes rs
  | .table s | .covered s => fieldShapes s
  | .keyed m s => .data (List.replicate m []) :: fieldShapes s
  | .set s => .set s :: fieldShapes s
  | .range lo hi => [.range lo hi]
  | .bool | .atom | .ordered .. => []
def rowShapes : List (List Sh) → List Sh
  | [] => []
  | ss :: rs => localShapes ss ++ rowShapes rs
def localShapes : List Sh → List Sh
  | [] => []
  | s :: ss => fieldShapes s ++ localShapes ss
end

/-- A literal can fit several shapes. Try another when a candidate
accepts the literals but does not support the body. -/
def withFixed {α} (Γ : List Sh) (vs : List V) (check : Sh → Option α) : Option α :=
  let shapes := .bool :: localShapes Γ
  -- A fixed set can draw its element type from e.g. the keys of a map.
  let cap := vs.foldl (fun n v => match v with | .list xs => max n xs.length | _ => n) 0
  (shapes ++ shapes.map Sh.set ++ shapes.map (Sh.ordered cap)).findSome? fun s => if vs.all s.still then check s else none

theorem withFixed_spec {α Γ vs} {check : Sh → Option α} {x}
    (h : withFixed Γ vs check = some x) : ∃ s, vs.all s.still = true ∧ check s = some x := by
  obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some h
  split at hs <;> try cases hs
  exact ⟨s, by assumption, hs⟩

theorem Seen.literal {N Γ env s v vs l Q} (choice : List.all vs (Sh.still s) = true)
    (mem : v ∈ vs) (seen : Seen N (s :: Γ) (v :: env) l Q) :
    Seen N Γ env l fun is env' => Q is (v :: env') := by
  obtain ⟨k, js, e, len, show_⟩ := seen
  refine ⟨k, js, e, len, fun is W sub env' r => show_ is W sub _ ?_⟩
  exact ⟨v, v, env, env', rfl, rfl, still_rel W (List.all_eq_true.mp choice v mem), r⟩

theorem Seen.constant {N Γ env s v l Q} (same : Sh.still s v = true)
    (seen : Seen N (s :: Γ) (v :: env) l Q) :
    Seen N Γ env l fun is env' => Q is (v :: env') := by
  obtain ⟨k, js, e, len, show_⟩ := seen
  exact ⟨k, js, e, len, fun is W sub env' r => show_ is W sub _
    ⟨v, v, env, env', rfl, rfl, still_rel W same, r⟩⟩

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

/-- Either every member lets evaluation continue, or there is a first
deciding member. The second case includes faults and gaps. -/
private theorem quant_members {b : Bool} {f : V → Res V} : ∀ xs : List V,
    (quant b f xs = .ok (.bool b) ∧ ∀ v ∈ xs, f v = .ok (.bool b)) ∨
    ∃ x ∈ xs, f x ≠ .ok (.bool b) ∧ quant b f xs = stopped (f x) ∧
      (Ascending xs → ∀ y ∈ xs, V.cmp y x = .lt → f y = .ok (.bool b))
  | [] => .inl ⟨rfl, by simp⟩
  | v :: vs => by
    by_cases go : f v = .ok (.bool b)
    · rw [quant_go go]
      rcases quant_members (b := b) (f := f) vs with ⟨e, all⟩ | ⟨x, m, no, e, before⟩
      · exact .inl ⟨e, List.forall_mem_cons.mpr ⟨go, all⟩⟩
      · exact .inr ⟨_, List.mem_cons_of_mem _ m, no, e, fun asc =>
          List.forall_mem_cons.mpr ⟨fun _ => go, before asc.2⟩⟩
    · refine .inr ⟨v, List.mem_cons_self, go, quant_stop go, fun asc y m lt => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [cmp_eq.mpr rfl] at lt; cases lt
      · have := cmp_trans (asc.1 y m) lt
        rw [cmp_eq.mpr rfl] at this
        cases this

private theorem quant_until {b : Bool} {f : V → Res V} {x : V} : ∀ {xs}, Ascending xs →
    x ∈ xs → (∀ y ∈ xs, V.cmp y x = .lt → f y = .ok (.bool b)) →
    f x ≠ .ok (.bool b) → quant b f xs = stopped (f x)
  | v :: vs, asc, m, before, stop => by
    rcases List.mem_cons.mp m with rfl | m
    · exact quant_stop stop
    · rw [quant_go (before v List.mem_cons_self (asc.1 x m))]
      exact quant_until asc.2 m (List.forall_mem_cons.mp before).2 stop

private def quantDomain (fs : List Core) (n : Nat) (Γ : List Sh) : Core → Bool
  | everyAtom => true
  | d => chk fs n Γ d (.set .atom)

private theorem quantDomain_rel {N} {is : List Nat} {n Γ d env env' k} {p q : Prog}
    {fs} (hp : p.funcs = fills N fs) (hq : q.funcs = fills is.length fs) (h : quantDomain fs n Γ d = true) (le : n ≤ k + 1)
    (W : Win N is) (R : RelAll N is Γ env env') :
    SameR (fun xs ys => Rel N is (.set .atom) (.list xs) (.list ys))
      (elements (eval p (k+1) env (fill N d))) (elements (eval q (k+1) env' (fill is.length d))) := by
  unfold quantDomain at h
  split at h
  · exact population_rel W
  · have r := chk_rel (p := p) (q := q) W hp hq h (k+1) le env env' R
    generalize eval p (k+1) env (fill N d) = x at r ⊢
    generalize eval q (k+1) env' (fill is.length d) = y at r ⊢
    cases x <;> cases y <;> first | exact r.elim | trivial | skip
    obtain ⟨xs, ys, rfl, rfl, vx, vy, m⟩ := r
    exact ⟨_, _, rfl, rfl, vx, vy, m⟩

/-! ## Expressions that look at all atoms -/

/-- `all` for `b = true`, and `exists` for `false`. It must take no atoms to see that the body lets the loop go on. -/
def widQ (b : Bool) (w : Wd) : Option Wd :=
  match if b then w.t else w.f with
  | some (_ + 1) => none
  | _ => some (if b then ⟨some 0, w.f.map (· + 1), w.x + 1⟩ else ⟨w.t.map (· + 1), some 0, w.x + 1⟩)

def widIte (c a b : Wd) : Wd where
  t := lmax (lplus c.t a.t) (lplus c.f b.t)
  f := lmax (lplus c.t a.f) (lplus c.f b.f)
  x := max c.x (max (c.t.getD 0 + a.x) (c.f.getD 0 + b.x))

/-- For `c || e` to hold, either operand can witness true. For
`c && e` to fail, either can witness false. A change to the left
operand is harmless only if that operand still returns a Boolean. -/
private def shortcut (d : Bool) (c e old : Wd) (total : Unit → Bool) : Wd :=
  if (c.lim (.ok (.bool (!d)))).getD 0 > 0 && total () then
    let lim := lmax (c.lim (.ok (.bool d))) (e.lim (.ok (.bool d)))
    if d then { old with t := lim } else { old with f := lim }
  else old

private def branchWidth (a b : Core) (wc wa wb : Wd) (total : Unit → Bool) : Wd :=
  let old := widIte wc wa wb
  match a, b with
  | .lit (.bool true), _ => shortcut true wc wb old total
  | _, .lit (.bool false) => shortcut false wc wa old total
  | _, _ => old

private def cardWidth (cap : Nat) : Wd := ⟨some 0, some (cap + 1), 0⟩

/-- On a fixed list each visited element can cost witnesses, even when
the loop continues. Bound a stop here or continuation through the tail. -/
def fixedWidth (b : Bool) (w : Wd) : Nat → Wd
  | 0 => if b then ⟨some 0, none, 0⟩ else ⟨none, some 0, 0⟩
  | n + 1 =>
    let u := fixedWidth b w n
    let pass := w.lim (.ok (.bool b))
    ⟨lmax w.t (lplus pass u.t), lmax w.f (lplus pass u.f), max w.x (pass.getD 0 + u.x)⟩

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
  exact ⟨ascending_ext (vx.ordered whole) (vy.ordered whole) (fixed_mem W whole vx.2 vy.2 m),
    fun v mem => still_rel W (member_still whole (vx.2 v mem))⟩

/-- The set is the same on both sides, including its order. The body
must need no witnesses to continue to the next member. -/
private def orderedWidth (b : Bool) (w : Wd) : Option Wd :=
  match if b then w.t else w.f with
  | some (_ + 1) => none
  | _ => some (if b then { w with t := some 0 } else { w with f := some 0 })

/-- One retained key can witness inequality. Equality survives every view. -/
private def mapWidth (equal : Bool) : Wd :=
  if equal then ⟨some 0, some 1, 0⟩ else ⟨some 1, some 0, 0⟩

private def mapTest (fs : List Core) (n : Nat) (Γ : List Sh) (equal : Bool) (a b : Core) : Option Wd :=
  match inf n Γ a <|> inf n Γ b with
  | some (.table s) =>
    if s.comparable && chk fs n Γ a (.table s) && chk fs n Γ b (.table s) then some (mapWidth equal)
    else none
  | _ => none

/-- Pay for at most `cap` continuing tests plus the final test. The
actual list can be empty, so each bound is available even then. -/
def boundedWidth (b : Bool) (w : Wd) (cap : Nat) : Wd :=
  let paid := cap * (w.lim (.ok (.bool b))).getD 0
  ⟨some (paid + w.t.getD 0), some (paid + w.f.getD 0), paid + w.x⟩

/-- When every body evaluation in the view is Boolean, retaining a
deciding member alone is enough for a stop. Passing still visits all
members. A fault or gap at a member cannot survive in a view that
keeps its witnesses, since the same test would have to succeed. -/
def stopBudget (b : Bool) (w old : Wd) (total : Unit → Bool) : Wd :=
  if decide ((w.lim (.ok (.bool b))).getD 0 > 0) &&
      (w.lim (.ok (.bool (!b)))).isSome && total () then
    if b then {old with f := w.f, x := w.x} else {old with t := w.t, x := w.x}
  else old

def widFixed (b : Bool) (Γ : List Sh) (vs : List V)
    (total : Sh → Bool) (body : Sh → Option Wd) : Option Wd :=
  withFixed Γ vs fun s => (body s).map fun w => stopBudget b w (fixedWidth b w vs.length) (fun _ => total s)

/-- Keep the ordinary check when possible. Only retry the true arm if
the condition supplies a tighter interval for a local. -/
def underGuard (Γ : List Sh) (c : Core) (check : List Sh → Option Wd) : Option Wd :=
  match check Γ with
  | some w => some w
  | none => (Guard.branch Γ c).bind check

theorem underGuard_some {Γ c check w} (h : underGuard Γ c check = some w) :
    check Γ = some w ∨ ∃ Δ, Guard.branch Γ c = some Δ ∧ check Δ = some w := by
  unfold underGuard at h
  split at h
  · cases h
    exact .inl (by assumption)
  · exact .inr (Option.bind_eq_some_iff.mp h)

def wid (fs : List Core) : Nat → List Sh → Core → Option Wd
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .lit (.bool true) => some ⟨some 0, none, 0⟩
    | .lit (.bool false) => some ⟨none, some 0, 0⟩
    | .op .isEmpty [rowUnion e] => match n with
      | m + 4 => match setHint (inf m (.atom :: Γ)) e with
        | some (.set s) => if s.whole && chk fs m (.atom :: Γ) e (.set s) then some ⟨some 0, some 1, 1⟩ else none
        | _ => none
      | _ => none
    | .op .isEmpty [a] =>
      if chk fs n Γ a (.set .atom) then some (cardWidth 0)
      else if chk fs (n + 1) Γ (.op .isEmpty [a]) .bool then some ⟨some 0, some 0, 0⟩ else none
    | .op (.rel .le) [.op .len [a], .lit (.int (.ofNat cap))] => match n with
      | m + 1 => if chk fs m Γ a (.set .atom) then some (cardWidth cap) else none
      | _ => none
    | .op .not [a] => (wid fs n Γ a).map fun w => ⟨w.f, w.t, w.x⟩
    | .ite c a b => match wid fs n Γ c, underGuard Γ c (fun Δ => wid fs n Δ a), wid fs n Γ b with
      | some wc, some wa, some wb => some (branchWidth a b wc wa wb (fun _ => Total.check fs n Γ c))
      | _, _, _ => none
    | .all (.lit (.list vs)) b => widFixed true Γ vs
        (fun s => Total.check fs n (s :: Γ) b) fun s => wid fs n (s :: Γ) b
    | .exists_ (.lit (.list vs)) b => widFixed false Γ vs
        (fun s => Total.check fs n (s :: Γ) b) fun s => wid fs n (s :: Γ) b
    | .all (.op (.range inc) [a, z]) body => match n with
      | m + 1 => (Interval.plan m Γ inc a z).bind fun (s, cap) =>
        (wid fs n (s :: Γ) body).map fun w =>
          stopBudget true w (boundedWidth true w cap) (fun _ => Total.check fs n (s :: Γ) body)
      | 0 => none
    | .exists_ (.op (.range inc) [a, z]) body => match n with
      | m + 1 => (Interval.plan m Γ inc a z).bind fun (s, cap) =>
        (wid fs n (s :: Γ) body).map fun w =>
          stopBudget false w (boundedWidth false w cap) (fun _ => Total.check fs n (s :: Γ) body)
      | 0 => none
    | .all d b => match inf n Γ d with
      | some (.ordered cap s) => (wid fs n (s :: Γ) b).map fun w =>
          stopBudget true w (boundedWidth true w cap) (fun _ => Total.check fs n (s :: Γ) b)
      | _ => if quantDomain fs n Γ d then (wid fs n (.atom :: Γ) b).bind (widQ true) else
          match (fixedDomain n Γ d).bind (fun s => (wid fs n (s :: Γ) b).bind (orderedWidth true)) with
          | some w => some w
          | none => Flat.plan true n Γ d b
    | .exists_ d b => match inf n Γ d with
      | some (.ordered cap s) => (wid fs n (s :: Γ) b).map fun w =>
          stopBudget false w (boundedWidth false w cap) (fun _ => Total.check fs n (s :: Γ) b)
      | _ => if quantDomain fs n Γ d then (wid fs n (.atom :: Γ) b).bind (widQ false) else
          match (fixedDomain n Γ d).bind (fun s => (wid fs n (s :: Γ) b).bind (orderedWidth false)) with
          | some w => some w
          | none => Flat.plan false n Γ d b
    | .call f es => match infs (inf n Γ) es, nth fs f with
      | some ss, some b => wid fs n ss.reverse b
      | _, _ => none
    | .op .eq [a, b] =>
      if chk fs (n + 1) Γ (.op .eq [a, b]) .bool then some ⟨some 0, some 0, 0⟩
      else if chk fs n Γ a (.set .atom) && chk fs n Γ b (.set .atom) then some (Availability.eqWidth true)
      else mapTest fs n Γ true a b
    | .op .ne [a, b] =>
      if chk fs (n + 1) Γ (.op .ne [a, b]) .bool then some ⟨some 0, some 0, 0⟩
      else if chk fs n Γ a (.set .atom) && chk fs n Γ b (.set .atom) then some (Availability.eqWidth false)
      else mapTest fs n Γ false a b
    | .op .subset [a, b] =>
      if chk fs (n + 1) Γ (.op .subset [a, b]) .bool then some ⟨some 0, some 0, 0⟩
      else match setHint (inf n Γ) a with
        | some (.set s) =>
          if s.whole && (chk fs n Γ a (.set s) && moves fs s n Γ true b) then
            some ⟨some 0, some (if moves fs s n Γ false b then 0 else 1), 1⟩
          else none
        | _ => none
    | e => if chk fs (n + 1) Γ e .bool then some ⟨some 0, some 0, 0⟩ else none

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

section
variable {P : Nat → Prog} {fs : List Core} {N : Nat}

private theorem fixed_go (b : Bool) (w : Wd) (n : Nat) (r : Res V) :
    Most (lplus (w.lim (.ok (.bool b))) ((fixedWidth b w n).lim r))
      ((fixedWidth b w (n + 1)).lim r) := by
  rcases three r with rfl | rfl | ⟨h, _⟩
  · exact .right
  · exact .right
  · rw [h, h, fixedWidth]
    cases w.lim (.ok (.bool b)) with
    | none => intro _ e; cases e
    | some m => exact .nat (Nat.le_max_right _ _)

private theorem fixed_stop (b : Bool) (w : Wd) (n : Nat) (r : Res V) :
    Most (w.lim r) ((fixedWidth b w (n + 1)).lim (stopped r)) := by
  rcases three r with rfl | rfl | ⟨h, _⟩
  · exact .left
  · exact .left
  · rw [h]
    have e : ∀ u : Wd, u.lim (stopped r) = some u.x := by
      intro u
      cases r with
      | ok v =>
        cases v <;> first | rfl | exact h u
      | _ => rfl
    rw [e]
    exact .nat (Nat.le_max_left _ _)

private theorem max_add_le {a b c : Option Nat} {n : Nat} (h : c.getD 0 ≤ n + a.getD 0) :
    (lmax a (lplus b c)).getD 0 ≤ n + b.getD 0 + a.getD 0 := by
  cases a <;> cases b <;> cases c <;> simp only [lmax, lplus, Option.getD] at * <;> omega

private theorem bounded_cost (b : Bool) (w : Wd) {n cap : Nat} (len : n ≤ cap) (r : Res V) :
    Most ((fixedWidth b w n).lim r) ((boundedWidth b w cap).lim r) := by
  let pass := (w.lim (.ok (.bool b))).getD 0
  have cost : ∀ m, ((fixedWidth b w m).t.getD 0 ≤ m * pass + w.t.getD 0) ∧
      ((fixedWidth b w m).f.getD 0 ≤ m * pass + w.f.getD 0) ∧
      (fixedWidth b w m).x ≤ m * pass + w.x := by
    intro m
    induction m with
    | zero => cases b <;> simp [fixedWidth]
    | succ m ih =>
      simp only [fixedWidth, Nat.succ_mul]
      refine ⟨max_add_le ih.1, max_add_le ih.2.1, ?_⟩
      change max w.x (pass + _) ≤ _
      omega
  obtain ⟨t, f, x⟩ := cost n
  have le := Nat.mul_le_mul_right pass len
  rcases three r with rfl | rfl | ⟨h, _⟩
  · intro k e
    change (fixedWidth b w n).t = some k at e
    rw [e] at t
    exact ⟨_, rfl, show k ≤ cap * pass + w.t.getD 0 by simpa only [Option.getD] using Nat.le_trans t (Nat.add_le_add_right le _)⟩
  · intro k e
    change (fixedWidth b w n).f = some k at e
    rw [e] at f
    exact ⟨_, rfl, show k ≤ cap * pass + w.f.getD 0 by simpa only [Option.getD] using Nat.le_trans f (Nat.add_le_add_right le _)⟩
  · rw [h, h]
    exact .nat (Nat.le_trans x (Nat.add_le_add_right le _))

private theorem list_seen (b : Bool) {n Γ vs body w s} (choice : ∀ v ∈ vs, Sh.still s v = true)
    (h : Shows P N (s :: Γ) n body w) {k} (le : n ≤ k) (env) :
    let f := fun (M : Nat) (e : List V) (v : V) => eval (P M) k (v :: e) (fill M body)
    Seen N Γ env ((fixedWidth b w vs.length).lim (quant b (f N env) vs)) fun is env' =>
      SameR (Rel N is .bool) (quant b (f N env) vs) (quant b (f is.length env') vs) := by
  intro f
  suffices ∀ xs : List V, xs ⊆ vs →
      Seen N Γ env ((fixedWidth b w xs.length).lim (quant b (f N env) xs)) fun is env' =>
        SameR (Rel N is .bool) (quant b (f N env) xs) (quant b (f is.length env') xs) from
    this vs (fun _ m => m)
  intro xs
  induction xs with
  | nil =>
    intro _
    cases b <;> exact Seen.always (k := 0) fun _ _ _ _ => ⟨_, rfl, rfl⟩
  | cons v xs ih =>
    intro mem
    have first : Seen N Γ env (w.lim (f N env v)) fun is env' =>
        SameR (Rel N is .bool) (f N env v) (f is.length env' v) :=
      Seen.constant (choice v (mem (List.mem_cons_self ..))) (h k le (v :: env))
    rw [List.length_cons]
    by_cases go : f N env v = .ok (.bool b)
    · rw [quant_go go]
      rw [go] at first
      have rest := ih (fun _ m => mem (List.mem_cons_of_mem _ m))
      have pair := first.both rest (R := fun is env' =>
        SameR (Rel N is .bool) (quant b (f N env) xs) (quant b (f is.length env') (v :: xs)))
        (fun _ _ _ _ a z => by rw [quant_go (same_bool a)]; exact z)
      exact pair.mono (fixed_go b w xs.length _) fun _ _ _ _ x => x
    · rw [quant_stop go]
      refine first.mono (fixed_stop b w xs.length _) fun is env' _ _ same => ?_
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

namespace Flat

private theorem decide_list {b : Bool} {f : V → Res V} {xs x}
    (m : x ∈ xs) (stop : f x = .ok (.bool (!b)))
    (all : ∀ v ∈ xs, ∃ c, f v = .ok (.bool c)) :
    quant b f xs = .ok (.bool (!b)) := by
  rcases quant_members (b := b) (f := f) xs with ⟨_, go⟩ | ⟨v, mv, notGo, e, _⟩
  · rw [go x m] at stop
    cases b <;> cases stop
  · obtain ⟨c, ec⟩ := all v mv
    rw [e, ec]
    rw [ec] at notGo
    cases b <;> cases c <;> first | rfl | exact (notGo rfl).elim

private theorem all_go {b : Bool} {f : V → Res V} {xs}
    (h : ∀ v ∈ xs, f v = .ok (.bool b)) : quant b f xs = .ok (.bool b) := by
  rcases quant_members (b := b) (f := f) xs with ⟨e, _⟩ | ⟨v, m, stop, _⟩
  · exact e
  · exact (stop (h v m)).elim

private theorem decide_cost {b s r} (no : r ≠ Res.ok (V.bool b)) :
    (cost b s).lim (stopped r) = some s.slots := by
  cases r with
  | ok v => cases v <;> try (cases b <;> rfl)
            rename_i c
            cases c <;> cases b <;> first | rfl | exact (no rfl).elim
  | _ => cases b <;> rfl

theorem seen {n Γ d body w k} (b : Bool) (h : plan b n Γ d body = some w)
    (le : n ≤ k) (env) :
    let run := fun (M : Nat) (e : List V) => (elements (eval (P M) k e (fill M d))).bind
      (quant b (fun v => eval (P M) k (v :: e) (fill M body)))
    Seen N Γ env (w.lim (run N env)) fun is env' => SameR (Rel N is .bool) (run N env) (run is.length env') := by
  unfold plan at h
  split at h <;> try cases h
  rename_i s hint
  split at h <;> cases h
  rename_i good
  simp only [Bool.and_eq_true] at good
  let f := fun M e v => eval (P M) k (v :: e) (fill M body)
  let items := fun M e => elements (eval (P M) k e (fill M d))
  have agree : ∀ is env', Win N is → RelAll N is Γ env env' →
      SameR (fun xs ys => Rel N is (.set s) (.list xs) (.list ys)) (items N env) (items is.length env') := by
    intro is env' W R
    have t := inf_rel (p := P N) (q := P is.length) W hint k le env env' R
    unfold items
    generalize eval (P N) k env (fill N d) = u at t ⊢
    generalize eval (P is.length) k env' (fill is.length d) = v at t ⊢
    cases u <;> cases v <;> first | exact t.elim | exact True.intro | skip
    obtain ⟨xs, ys, rfl, rfl, r⟩ := t
    exact ⟨xs, ys, rfl, rfl, r⟩
  have check : ∀ {is env' x y}, Win N is → RelAll N is Γ env env' → Rel N is s x y →
      ∃ c, f N env x = .ok (.bool c) ∧ f is.length env' y = .ok (.bool c) :=
    fun W R r => test (Γ := s :: Γ) W ⟨_, _, _, _, rfl, rfl, r, R⟩ good.2.1 good.2.2 le
  change Seen N Γ env ((cost b s).lim ((items N env).bind (quant b (f N env)))) fun is env' =>
    SameR _ ((items N env).bind (quant b (f N env))) ((items is.length env').bind (quant b (f is.length env')))
  generalize items N env = r at agree ⊢
  cases r with
  | fault | gap =>
    all_goals
      cases b <;> refine .always fun is env' W R => ?_
      all_goals
        have t := agree is env' W R
        generalize items is.length env' = z at t ⊢
        cases z <;> first | exact t.elim | trivial
  | ok xs =>
    have members : ∀ is env', Win N is → RelAll N is Γ env env' → ∃ ys,
        items is.length env' = .ok ys ∧ ValidSet N s xs ∧ ValidSet is.length s ys ∧
        ∀ x y, Rel N is s x y → (x ∈ xs ↔ y ∈ ys) := by
      intro is env' W R
      have t := agree is env' W R
      generalize items is.length env' = z at t ⊢
      cases z <;> try exact t.elim
      obtain ⟨_, _, e, e', vx, vy, m⟩ := t
      cases e
      cases e'
      exact ⟨_, rfl, vx, vy, m⟩
    simp only [Res.bind]
    rcases quant_members (b := b) (f := f N env) xs with ⟨e, go⟩ | ⟨x, mx, no, e, _⟩
    · have pass : (cost b s).lim (.ok (.bool b)) = some 0 := by cases b <;> rfl
      rw [e, pass]
      refine .always fun is env' W R => ?_
      obtain ⟨ys, view, _, valid, mem⟩ := members is env' W R
      have all : ∀ y ∈ ys, f is.length env' y = .ok (.bool b) := by
        intro y my
        obtain ⟨x, xy⟩ := original W good.1 ((valid.2 y my).2 _ (Nat.le_refl _))
        obtain ⟨c, ex, ey⟩ := check W R xy
        rw [go x ((mem x y xy).mpr my)] at ex
        cases ex
        exact ey
      rw [view]
      change SameR _ _ (quant b _ _)
      rw [all_go all]
      exact ⟨b, rfl, rfl⟩
    · rw [e, decide_cost no]
      by_cases fits : Fits N s x
      · refine (retain (Γ := Γ) (env := env) good.1 fits).mono (.refl _) ?_
        rintro is env' W R ⟨y, xy⟩
        obtain ⟨ys, view, _, valid, mem⟩ := members is env' W R
        obtain ⟨c, ex, ey⟩ := check W R xy
        have diff : c = !b := by rw [ex] at no; cases b <;> cases c <;> first | rfl | exact (no rfl).elim
        subst c
        have all : ∀ z ∈ ys, ∃ d, f is.length env' z = .ok (.bool d) := by
          intro z mz
          obtain ⟨u, uz⟩ := original W good.1 ((valid.2 z mz).2 _ (Nat.le_refl _))
          obtain ⟨d, _, ed⟩ := check W R uz
          exact ⟨d, ed⟩
        rw [view, ex]
        change SameR _ _ (quant b _ _)
        rw [decide_list ((mem x y xy).mp mx) ey all]
        exact ⟨!b, rfl, rfl⟩
      · refine .always fun is env' W R => ?_
        obtain ⟨_, _, valid, _⟩ := members is env' W R
        exact (fits ((valid.2 x mx).2 _ (Nat.le_refl _))).elim

end Flat

private theorem stop_seen (T : Text P fs) (b : Bool) {n Γ body w s} {vs : List V} (base : Wd)
    (cost : ∀ r, Most ((fixedWidth b w vs.length).lim r) (base.lim r))
    (choice : ∀ v ∈ vs, Sh.still s v = true) (h : Shows P N (s :: Γ) n body w)
    {k} (le : n ≤ k) (env) :
    let f := fun (M : Nat) (e : List V) (v : V) => eval (P M) k (v :: e) (fill M body)
    Seen N Γ env ((stopBudget b w base (fun _ => Total.check fs n (s :: Γ) body)).lim (quant b (f N env) vs)) fun is env' =>
      SameR (Rel N is .bool) (quant b (f N env) vs) (quant b (f is.length env') vs) := by
  intro f
  have fallback : Seen N Γ env (base.lim (quant b (f N env) vs)) fun is env' =>
      SameR (Rel N is .bool) (quant b (f N env) vs) (quant b (f is.length env') vs) :=
    (list_seen b choice h le env).mono (cost _) fun _ _ _ _ r => r
  simp only [stopBudget]
  split
  · rename_i good
    simp only [Bool.and_eq_true] at good
    rcases quant_members (b := b) (f := f N env) vs with ⟨go, _⟩ | ⟨v, m, no, stop, _⟩
    · refine fallback.mono ?_ fun _ _ _ _ r => r
      rw [go]
      cases b <;> exact .refl _
    · have witness : Seen N Γ env (w.lim (f N env v)) fun is env' =>
          SameR (Rel N is .bool) (f N env v) (f is.length env' v) :=
        Seen.constant (choice v m) (h k le (v :: env))
      rw [stop]
      refine witness.mono ?_ ?_
      · generalize f N env v = r at no ⊢
        cases r with
        | ok v =>
          cases v <;> try (cases b <;> exact .refl _)
          rename_i c
          cases b <;> cases c <;> first | exact .refl _ | exact (no rfl).elim
        | _ => cases b <;> exact .refl _
      intro is env' W R pair
      have total : ∀ y ∈ vs, ∃ c, f is.length env' y = .ok (.bool c) := by
        intro y my
        exact Total.returns T good.2 le W ⟨y, y, env, env', rfl, rfl, still_rel W (choice y my), R⟩
      -- A non-Boolean result at the stop would have to agree with a
      -- Boolean at that same member in the view.
      obtain ⟨c, val⟩ := total v m
      have orig : f N env v = .ok (.bool c) := by
        rw [val] at pair
        generalize f N env v = r at pair ⊢
        cases r <;> try exact pair.elim
        obtain ⟨d, h, eq⟩ := pair
        cases eq
        rw [h]
      have dec : c = !b := by
        rw [orig] at no
        cases b <;> cases c <;> first | rfl | exact (no rfl).elim
      rw [dec] at val orig
      rw [orig, Flat.decide_list m val total]
      exact ⟨!b, rfl, rfl⟩
  · exact fallback

private theorem ordered_agree {n Γ d s cap k is env env'} {p q : Prog}
    (hint : inf n Γ d = some (.ordered cap s)) (le : n ≤ k)
    (W : Win N is) (R : RelAll N is Γ env env') :
    SameR (SameList s cap) (eval p k env (fill N d)) (eval q k env' (fill is.length d)) :=
  inf_rel W hint k le env env' R

/-- A bounded domain might be empty. Keep a numeric budget for each
result even on inputs that have no related view. -/
private theorem bounded_some (b : Bool) (w : Wd) (cap : Nat) (total : Unit → Bool)
    (r : Res V) : ∃ k, (stopBudget b w (boundedWidth b w cap) total).lim r = some k := by
  unfold stopBudget
  split
  · rename_i good
    obtain ⟨n, ok⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
    rcases three r with rfl | rfl | ⟨ne, _⟩
    · cases b <;> first | exact ⟨n, ok⟩ | exact ⟨_, rfl⟩
    · cases b <;> first | exact ⟨n, ok⟩ | exact ⟨_, rfl⟩
    · rw [ne]; exact ⟨_, rfl⟩
  · rcases three r with rfl | rfl | ⟨ne, _⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rw [ne]; exact ⟨_, rfl⟩

private theorem bounded_seen (T : Text P fs) (b : Bool) {n Γ d body w s cap k}
    (agree : ∀ {is env env'}, Win N is → RelAll N is Γ env env' →
      SameR (SameList s cap) (eval (P N) k env (fill N d)) (eval (P is.length) k env' (fill is.length d)))
    (h : Shows P N (s :: Γ) n body w) (le : n ≤ k) (env) :
    let run := fun (M : Nat) (e : List V) => (elements (eval (P M) k e (fill M d))).bind
      (quant b (fun v => eval (P M) k (v :: e) (fill M body)))
    Seen N Γ env ((stopBudget b w (boundedWidth b w cap) (fun _ => Total.check fs n (s :: Γ) body)).lim (run N env)) fun is env' =>
      SameR (Rel N is .bool) (run N env) (run is.length env') := by
  let f := fun M e v => eval (P M) k (v :: e) (fill M body)
  let items := fun M e => eval (P M) k e (fill M d)
  have same : ∀ is env', Win N is → RelAll N is Γ env env' →
      SameR (SameList s cap) (items N env) (items is.length env') := fun _ _ => agree
  let budget := stopBudget b w (boundedWidth b w cap) (fun _ => Total.check fs n (s :: Γ) body)
  change Seen N Γ env (budget.lim ((elements (items N env)).bind (quant b (f N env)))) fun is env' =>
    SameR _ ((elements (items N env)).bind (quant b (f N env))) ((elements (items is.length env')).bind (quant b (f is.length env')))
  generalize items N env = r at same ⊢
  cases r with
  | fault | gap =>
    all_goals
      refine .always fun is env' W R => ?_
      have t := same is env' W R
      generalize items is.length env' = z at t ⊢
      cases z <;> first | exact t.elim | trivial
  | ok v =>
    by_cases ok : ∃ xs : List V, v = .list xs ∧ xs.length ≤ cap ∧ ∀ x ∈ xs, s.still x = true
    · obtain ⟨xs, rfl, len, valid⟩ := ok
      refine (stop_seen T b _ (bounded_cost b w len) valid h le env).mono (.refl _) fun is env' W R q => ?_
      have t := same is env' W R
      generalize items is.length env' = z at t ⊢
      cases z <;> try exact t.elim
      obtain ⟨ys, e, rfl, _⟩ := t
      cases e
      exact q
    · have no : ∀ is env', Win N is → ¬RelAll N is Γ env env' := by
        intro is env' W R
        have t := same is env' W R
        generalize items is.length env' = z at t
        cases z <;> try exact t.elim
        obtain ⟨xs, e, _, valid⟩ := t
        exact ok ⟨xs, e, valid⟩
      generalize (elements (.ok v)).bind (quant b (f N env)) = r
      obtain ⟨_, eq⟩ := bounded_some b w cap (fun _ => Total.check fs n (s :: Γ) body) r
      rw [eq]
      exact .always fun is env' W R => (no is env' W R).elim

private theorem quant_seen (T : Text P fs) (b : Bool) {n Γ d body w w' k}
    (domain : quantDomain fs n Γ d = true) (h : Shows P N (.atom :: Γ) n body w)
    (q : widQ b w = some w') (le : n ≤ k+1) (env) :
    let run := fun (M : Nat) (e : List V) => (elements (eval (P M) (k+1) e (fill M d))).bind
      (quant b (fun v => eval (P M) (k+1) (v :: e) (fill M body)))
    Seen N Γ env (w'.lim (run N env)) fun is env' => SameR (Rel N is .bool) (run N env) (run is.length env') := by
  let f := fun M e v => eval (P M) (k+1) (v :: e) (fill M body)
  let items := fun M e => elements (eval (P M) (k+1) e (fill M d))
  have agree : ∀ is env', Win N is → RelAll N is Γ env env' →
      SameR (fun xs ys => Rel N is (.set .atom) (.list xs) (.list ys)) (items N env) (items is.length env') :=
    fun _ _ W R => quantDomain_rel (T.funcs _) (T.funcs _) domain le W R
  change Seen N Γ env (w'.lim ((items N env).bind (quant b (f N env)))) fun is env' =>
    SameR _ ((items N env).bind (quant b (f N env))) ((items is.length env').bind (quant b (f is.length env')))
  generalize items N env = r at agree ⊢
  cases r with
  | fault | gap =>
    all_goals
      refine .always fun is env' W R => ?_
      have t := agree is env' W R
      generalize items is.length env' = z at t ⊢
      cases z <;> first | exact t.elim | trivial
  | ok xs =>
    have members : ∀ is env', Win N is → RelAll N is Γ env env' → ∃ ys,
        items is.length env' = .ok ys ∧ ValidSet N .atom xs ∧ ValidSet is.length .atom ys ∧
        ∀ i j, is[j]? = some i → (atomV i ∈ xs ↔ atomV j ∈ ys) := by
      intro is env' W R
      have t := agree is env' W R
      generalize items is.length env' = z at t ⊢
      cases z <;> try exact t.elim
      obtain ⟨_, _, e, e', vx, vy, m⟩ := t
      cases e
      cases e'
      exact ⟨_, rfl, vx, vy, fun i j at_ => m _ _ ⟨j, i, at_, rfl, rfl⟩⟩
    have go : ∀ i, f N env (atomV i) = .ok (.bool b) → ∀ is, Win N is → ∀ env' j, RelAll N is Γ env env' →
        is[j]? = some i → f is.length env' (atomV j) = .ok (.bool b) := by
      intro i e is W env' j R at_
      obtain ⟨m, S, lim, len, s⟩ := h (k+1) le (atomV i :: env)
      have zero : m = 0 := by
        change w.lim (f N env (atomV i)) = _ at lim
        rw [e] at lim
        unfold widQ at q
        cases b <;> simp only [Wd.lim] at lim <;> simp only [lim] at q <;> cases m <;> first | rfl | cases q
      have : S = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
      subst this
      have t := s is W (fun _ h => by cases h) (atomV j :: env') ⟨_, _, _, _, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, R⟩
      change SameR _ (f N env (atomV i)) _ at t
      rw [e] at t
      exact same_bool t
    simp only [Res.bind]
    rcases quant_members (b := b) (f := f N env) xs with ⟨e, all⟩ | ⟨x, mx, no, e, before⟩
    · rw [e]
      have : w'.lim (.ok (.bool b)) = some 0 := by
        unfold widQ at q
        split at q <;> cases q
        cases b <;> rfl
      rw [this]
      refine .always fun is env' W R => ?_
      obtain ⟨ys, eq, _, vy, m⟩ := members is env' W R
      simp only [eq]
      rcases quant_members (b := b) (f := f is.length env') ys with ⟨e', _⟩ | ⟨y, hy, no, _⟩
      · rw [e']; exact ⟨b, rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((vy.1 rfl).2 y hy)
        have at_ := List.getElem?_eq_getElem (l := is) (i := j) (List.mem_range.mp hj)
        exact absurd (go _ (all _ ((m _ _ at_).mpr hy)) is W env' j R at_) no
    · rw [e]
      have at_x := h (k+1) le (x :: env)
      change Seen _ _ _ (w.lim (f N env x)) _ at at_x
      have bound : ∀ a, w.lim (f N env x) = some a →
          Most (some (a + 1)) (w'.lim (stopped (f N env x))) := by
        intro a la
        generalize f N env x = r at la no ⊢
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
      obtain ⟨a, _, la, _, _⟩ := id at_x
      rw [la] at at_x
      apply Seen.mono (P := fun is env' => SameR (Rel N is .bool) (stopped (f N env x))
        ((items is.length env').bind (quant b (f is.length env')))) _ (bound a la) fun _ _ _ _ t => t
      by_cases ok : x ∈ atoms N
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ok
        refine at_x.keep (List.mem_range.mp hi) fun is env' j W R at_ same => ?_
        obtain ⟨ys, eq, vx, vy, m⟩ := members is env' W R
        rw [eq]
        simp only [Res.bind]
        change SameR _ (f N env (atomV i)) (f is.length env' (atomV j)) at same
        have stop : f is.length env' (atomV j) ≠ .ok (.bool b) := by
          intro e'
          rw [e'] at same
          apply no
          generalize f N env (atomV i) = r at same ⊢
          cases r <;> first | exact same.elim | (obtain ⟨c, rfl, e⟩ := same; cases e; rfl)
        have prior : ∀ y ∈ ys, V.cmp y (atomV j) = .lt → f is.length env' y = .ok (.bool b) := by
          intro y my lt
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp ((vy.1 rfl).2 y my)
          have hj' := List.mem_range.mp hj'
          have at' := List.getElem?_eq_getElem (l := is) (i := j') hj'
          rw [cmp_atom, ncmp_lt] at lt
          have earlier := List.pairwise_iff_getElem.mp W.rising j' j hj' (List.getElem?_eq_some_iff.mp at_).1 lt
          rw [(List.getElem?_eq_some_iff.mp at_).2] at earlier
          exact go _ (before (vx.1 rfl).1 _ ((m _ _ at').mpr my) (cmp_atom.trans (ncmp_lt.mpr earlier))) is W env' j' R at'
        rw [quant_until (vy.1 rfl).1 ((m i j at_).mp mx) prior stop]
        generalize f N env (atomV i) = r at same ⊢
        generalize f is.length env' (atomV j) = r' at same ⊢
        cases r <;> cases r' <;> try exact same.elim
        · obtain ⟨c, rfl, rfl⟩ := same
          exact ⟨c, rfl, rfl⟩
        · trivial
        · trivial
      · refine .always fun is env' W R => ?_
        obtain ⟨_, _, vx, _⟩ := members is env' W R
        exact absurd ((vx.1 rfl).2 x mx) ok

private theorem guarded_seen {n Γ c a wa}
    (ha : Shows P N Γ n a wa ∨ ∃ Δ, Guard.branch Γ c = some Δ ∧ Shows P N Δ n a wa)
    {k env} (le : n ≤ k) (yes : eval (P N) k env (fill N c) = .ok (.bool true)) :
    Seen N Γ env (wa.lim (eval (P N) k env (fill N a))) fun is env' =>
      SameR (Rel N is .bool) (eval (P N) k env (fill N a)) (eval (P is.length) k env' (fill is.length a)) := by
  rcases ha with h | ⟨Δ, cond, h⟩
  · exact h k le env
  obtain ⟨m, js, e, len, keep⟩ := h k le env
  exact ⟨m, js, e, len, fun is W sub env' R => keep is W sub env' (Guard.sound cond yes R)⟩

theorem ite_seen {n Γ c a b wc wa wb} (hc : Shows P N Γ n c wc)
    (ha : Shows P N Γ n a wa ∨ ∃ Δ, Guard.branch Γ c = some Δ ∧ Shows P N Δ n a wa)
    (hb : Shows P N Γ n b wb) :
    Shows P N Γ (n + 1) (.ite c a b) (widIte wc wa wb) := by
  intro k le env
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc := hc k (by omega) env
  have hb := hb k (by omega) env
  have step : ∀ M e, eval (P M) (k + 1) e (fill M (.ite c a b)) =
      onBool (eval (P M) k e (fill M c)) (fun _ => eval (P M) k e (fill M a)) (fun _ => eval (P M) k e (fill M b)) .fault .gap :=
    fun _ _ => by simp only [fill]; rfl
  simp only [step]
  rcases three (eval (P N) k env (fill N c)) with e | e | ⟨x, y⟩
  · rw [e] at hc ⊢
    have ha := guarded_seen ha (by omega) e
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

private def shortExpr (d : Bool) (c e : Core) : Core :=
  if d then .ite c (.lit (.bool true)) e else .ite c e (.lit (.bool false))

private theorem short_result {p : Prog} {k M env c e} {d : Bool} (pos : 0 < k) :
    eval p (k+1) env (fill M (shortExpr d c e)) = .ok (.bool d) ↔
      eval p k env (fill M c) = .ok (.bool d) ∨
      eval p k env (fill M c) = .ok (.bool (!d)) ∧ eval p k env (fill M e) = .ok (.bool d) := by
  have lit : eval p k env (fill M (.lit (.bool d))) = .ok (.bool d) := by
    cases k <;> first | rfl | omega
  have step : ∀ a b, eval p (k+1) env (fill M (.ite c a b)) =
      onBool (eval p k env (fill M c)) (fun _ => eval p k env (fill M a))
        (fun _ => eval p k env (fill M b)) .fault .gap := fun _ _ => by simp only [fill]; rfl
  cases d <;> simp only [shortExpr, Bool.false_eq_true, ↓reduceIte, step, lit] <;>
    generalize eval p k env (fill M c) = r <;>
    cases r with
    | ok v => cases v <;> first | (rename_i b; cases b <;> simp [onBool]) | simp [onBool]
    | _ => simp [onBool]

private theorem shortcut_seen (T : Text P fs) {n Γ c e wc we old} (d : Bool)
    (hc : Shows P N Γ n c wc)
    (he : ∀ {k env}, n ≤ k → eval (P N) k env (fill N c) = .ok (.bool (!d)) →
      Seen N Γ env (we.lim (eval (P N) k env (fill N e))) fun is env' =>
        SameR (Rel N is .bool) (eval (P N) k env (fill N e)) (eval (P is.length) k env' (fill is.length e)))
    (base : Shows P N Γ (n+1) (shortExpr d c e) old) :
    Shows P N Γ (n+1) (shortExpr d c e) (shortcut d wc we old (fun _ => Total.check fs n Γ c)) := by
  unfold shortcut
  split
  · rename_i gate
    have good := (Bool.and_eq_true_iff.mp gate).2
    intro k le env
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have lt : n ≤ k := by omega
    have pos : 0 < k := by
      have : n ≠ 0 := by rintro rfl; cases good
      omega
    by_cases eq : eval (P N) (k+1) env (fill N (shortExpr d c e)) = .ok (.bool d)
    · rw [eq]
      have lim : (if d then {old with t := lmax (wc.lim (.ok (.bool d))) (we.lim (.ok (.bool d)))}
                  else {old with f := lmax (wc.lim (.ok (.bool d))) (we.lim (.ok (.bool d)))}).lim (.ok (.bool d)) =
          lmax (wc.lim (.ok (.bool d))) (we.lim (.ok (.bool d))) := by cases d <;> rfl
      rw [lim]
      rcases (short_result pos).mp eq with left | ⟨cont, right⟩
      · have seen := hc _ lt env
        rw [left] at seen
        refine seen.mono .left fun is env' _ _ r => ?_
        rw [(short_result pos).mpr (.inl (same_bool r))]
        exact ⟨d, rfl, rfl⟩
      · have seen := he lt cont
        rw [right] at seen
        refine seen.mono .right fun is env' W R r => ?_
        obtain ⟨b, val⟩ := Total.returns T good lt W R
        have choice : b = d ∨ b = !d := by cases b <;> cases d <;> decide
        rw [(short_result pos).mpr (choice.imp (fun h => h ▸ val) fun h => ⟨h ▸ val, same_bool r⟩)]
        exact ⟨d, rfl, rfl⟩
    · apply (base _ le env).mono _ fun _ _ _ _ h => h
      generalize eval (P N) (k+1) env (fill N (shortExpr d c e)) = r at eq ⊢
      cases d <;> cases r with
      | ok v => cases v <;> first | exact .refl _ | (rename_i b; cases b <;> first | exact .refl _ | exact (eq rfl).elim)
      | _ => exact .refl _
  · exact base

private theorem branch_seen (T : Text P fs) {n Γ c a b wc wa wb} (hc : Shows P N Γ n c wc)
    (ha : Shows P N Γ n a wa ∨ ∃ Δ, Guard.branch Γ c = some Δ ∧ Shows P N Δ n a wa)
    (hb : Shows P N Γ n b wb) :
    Shows P N Γ (n+1) (.ite c a b) (branchWidth a b wc wa wb (fun _ => Total.check fs n Γ c)) := by
  have old := ite_seen hc ha hb
  simp only [branchWidth]
  split
  · exact shortcut_seen T true hc (fun le _ => hb _ le _) old
  · exact shortcut_seen T false hc (fun le yes => guarded_seen ha le yes) old
  · exact old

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
              (fun a b => (rel_eq W rfl a b).mp rfl) (distinct_values (vy.1 rfl).1) ?_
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
              (fun a b => (rel_eq W rfl a b).mpr rfl) ((distinct_values nd).sublist sub) ?_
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

/-- Any retained owner refutes emptiness. Failures need at most the first
worker where a row could not be evaluated. -/
private theorem empty_rows (T : Text P fs) {n Γ e s} (o : Sh.whole s = true) (h : chk fs n (.atom :: Γ) e (.set s) = true) :
    Shows P N Γ (n + 5) (.op .isEmpty [rowUnion e]) ⟨some 0, some 1, 1⟩ := by
  intro k le env
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  let f := fun M (vs : List V) (v : V) => eval (P M) k (v :: vs) (fill M e)
  have agree : ∀ is vs, Win N is → RelAll N is Γ env vs → RowsRel N is s (f N env) (f is.length vs) :=
    fun _ _ W R j i at_ => chk_rel W (T.funcs _) (T.funcs _) h k (by omega) _ _
      ⟨_, _, _, _, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, R⟩
  simp only [empty_eval, eval_rows]
  rcases rows_cases (N := N) (f := f N env) with ⟨xs, all⟩ | ⟨fail, i, hi, _, stop⟩
  · change Seen N Γ env (Wd.lim ⟨some 0, some 1, 1⟩ ((rowSets N (f N env)).bind (atMost 0))) fun is vs =>
      SameR (Rel N is .bool) ((rowSets N (f N env)).bind (atMost 0)) ((rowSets is.length (f is.length vs)).bind (atMost 0))
    rw [all.eval]
    cases xs with
    | nil =>
      refine Seen.always (k := 0) fun is vs W R => ?_
      obtain ⟨ys, eval, own⟩ := all.view W o (agree _ _ W R)
      have empty : ys = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun x m => ?_
        obtain ⟨i, member, owner⟩ := (own x).mp m
        exact List.not_mem_nil ((all.mem x).mpr ⟨i, W.small i member, owner⟩)
      rw [eval, empty]
      exact ⟨true, rfl, rfl⟩
    | cons x xs =>
      obtain ⟨i, hi, owner⟩ := (all.mem x).mp List.mem_cons_self
      refine ⟨1, [i], rfl, by simp [hi], fun is W sub vs R => ?_⟩
      obtain ⟨ys, eval, own⟩ := all.view W o (agree _ _ W R)
      have m := (own x).mpr ⟨i, sub i List.mem_cons_self, owner⟩
      rw [eval]
      cases ys with
      | nil => cases m
      | cons => exact ⟨false, rfl, rfl⟩
  · have lim : Wd.lim ⟨some 0, some 1, 1⟩ ((rowSets N (f N env)).bind (atMost 0)) = some 1 := by
      cases e : rowSets N (f N env) <;> first | rfl | exact (fail ⟨_, e⟩).elim
    rw [lim]
    refine ⟨1, [i], rfl, by simp [hi], fun is W sub vs R => ?_⟩
    exact (stop W (sub i List.mem_cons_self) (agree _ _ W R)).bind fun _ _ h => h.elim

private theorem chk_shows (T : Text P fs) {n Γ e} (c : chk fs n Γ e .bool = true) :
    Shows P N Γ n e ⟨some 0, some 0, 0⟩ := by
  intro k le env
  have : Wd.lim ⟨some 0, some 0, 0⟩ (eval (P N) k env (fill N e)) = some 0 := by
    rcases three (eval (P N) k env (fill N e)) with e | e | ⟨e, _⟩
    · rw [e]; rfl
    · rw [e]; rfl
    · exact e _
  rw [this]
  exact .always fun is env' W R => chk_rel W (T.funcs _) (T.funcs _) c k le env env' R
private def compared (equal : Bool) (x y : Res V) : Res V :=
  x.bind fun a => y.bind fun b => .ok (.bool (if equal then a.same b else !a.same b))

private theorem compared_seen {s : Sh} {Γ env x y} {u v : List Nat → List V → Res V}
    (equal : Bool) (c : s.comparable = true)
    (left : ∀ is env', Win N is → RelAll N is Γ env env' → SameR (Rel N is (.table s)) x (u is env'))
    (right : ∀ is env', Win N is → RelAll N is Γ env env' → SameR (Rel N is (.table s)) y (v is env')) :
    Seen N Γ env ((mapWidth equal).lim (compared equal x y)) fun is env' =>
      SameR (Rel N is .bool) (compared equal x y) (compared equal (u is env') (v is env')) := by
  cases x with
  | fault | gap =>
    refine Seen.always (k := (mapWidth equal).x) fun is env' W R => ?_
    have t := left is env' W R
    generalize u is env' = z at t ⊢
    cases z <;> first | exact t.elim | trivial
  | ok a =>
    cases y with
    | fault | gap =>
      refine Seen.always (k := (mapWidth equal).x) fun is env' W R => ?_
      have l := left is env' W R
      generalize u is env' = val at l ⊢
      cases val <;> try exact l.elim
      have t := right is env' W R
      generalize v is env' = z at t ⊢
      cases z <;> first | exact t.elim | trivial
    | ok b =>
      obtain ⟨ids, len, see⟩ := compare_tables (N := N) c a b
      refine ⟨if a.same b then 0 else 1, ids, ?_, len, fun is W sub env' R => ?_⟩
      · cases equal <;> simp only [mapWidth, compared, Res.bind] <;> cases a.same b <;> rfl
      · dsimp only
        have l := left is env' W R
        have r := right is env' W R
        generalize u is env' = z at l ⊢
        generalize v is env' = t at r ⊢
        cases z <;> try exact l.elim
        cases t <;> try exact r.elim
        simp only [compared, Res.bind, see is W sub _ _ l r]
        exact ⟨_, rfl, rfl⟩

private theorem mapTest_seen (T : Text P fs) {n Γ a b w} (equal : Bool) (h : mapTest fs n Γ equal a b = some w) :
    Shows P N Γ (n + 1) (.op (if equal then .eq else .ne) [a, b]) w := by
  unfold mapTest at h
  split at h <;> try cases h
  rename_i s _
  split at h <;> cases h
  rename_i good
  simp only [Bool.and_eq_true] at good
  intro k le env
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have step : ∀ M e, eval (P M) (k + 1) e (fill M (.op (if equal then .eq else .ne) [a, b])) =
      compared equal (eval (P M) k e (fill M a)) (eval (P M) k e (fill M b)) := by
    intro M e
    change (evals (eval (P M) k e) [fill M a, fill M b]).bind (apply (if equal then .eq else .ne)) = _
    rw [evals_cons, evals_cons]
    cases eval (P M) k e (fill M a) <;> cases eval (P M) k e (fill M b) <;> cases equal <;> rfl
  simp only [step]
  exact compared_seen equal good.1.1
    (fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) good.1.2 k (by omega) _ _ R)
    (fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) good.2 k (by omega) _ _ R)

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
    · split at h <;> try cases h
      split at h <;> try cases h
      split at h <;> cases h
      rename_i ok
      have ok := Bool.and_eq_true_iff.mp ok
      exact empty_rows T ok.1 ok.2
    · rename_i a _
      split at h
      · cases h
        rename_i info
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [empty_eval]
        exact card_seen (g := fun is env' => eval (P is.length) k env' (fill is.length a))
          fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) info k (by omega) _ _ R
      · split at h <;> cases h
        exact chk_shows T (by assumption)
    · rename_i a cap
      split at h <;> try cases h
      split at h <;> cases h
      rename_i info
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp only [size_eval]
      exact card_seen (g := fun is env' => eval (P is.length) k env' (fill is.length a))
        fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) info k (by omega) _ _ R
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
      rename_i check guard other
      refine branch_seen T (wid_seen T check) ?_ (wid_seen T other)
      rcases underGuard_some guard with plain | ⟨Δ, cond, narrowed⟩
      · exact .inl (wid_seen T plain)
      · exact .inr ⟨Δ, cond, wid_seen T narrowed⟩
    · obtain ⟨s, choice, good⟩ := withFixed_spec h
      have choice := List.all_eq_true.mp choice
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp good
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
        have : n ≠ 0 := by rintro rfl; cases hu
        omega⟩
      exact stop_seen T true _ (fun _ => .refl _) choice (wid_seen T hu) (k := k + 1) (by omega) env
    · obtain ⟨s, choice, good⟩ := withFixed_spec h
      have choice := List.all_eq_true.mp choice
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp good
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
        have : n ≠ 0 := by rintro rfl; cases hu
        omega⟩
      exact stop_seen T false _ (fun _ => .refl _) choice (wid_seen T hu) (k := k + 1) (by omega) env
    · split at h <;> try cases h
      obtain ⟨⟨s, cap⟩, plan, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact bounded_seen T true (fun W R => Interval.agree plan (by omega) W R) (wid_seen T hu) (k := k + 1) (by omega) env
    · split at h <;> try cases h
      obtain ⟨⟨s, cap⟩, plan, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact bounded_seen T false (fun W R => Interval.agree plan (by omega) W R) (wid_seen T hu) (k := k + 1) (by omega) env
    · split at h
      · rename_i cap s hint
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact bounded_seen T true (fun W R => ordered_agree hint (by omega) W R) (wid_seen T hu) (k := k) (by omega) env
      · split at h
        · rename_i dom
          obtain ⟨u, h, q⟩ := Option.bind_eq_some_iff.mp h
          intro k le env
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
            have : n ≠ 0 := by rintro rfl; cases h
            omega⟩
          exact quant_seen T true dom (wid_seen T h) q (k := k) (by omega) env
        · split at h
          · cases h
            rename_i dom
            obtain ⟨s, dom, checked⟩ := Option.bind_eq_some_iff.mp dom
            obtain ⟨u, checked, q⟩ := Option.bind_eq_some_iff.mp checked
            exact ordered_seen true dom (wid_seen T checked) q
          · intro k le env
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            exact Flat.seen true h (k := k) (by omega) env
    · split at h
      · rename_i cap s hint
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact bounded_seen T false (fun W R => ordered_agree hint (by omega) W R) (wid_seen T hu) (k := k) (by omega) env
      · split at h
        · rename_i dom
          obtain ⟨u, h, q⟩ := Option.bind_eq_some_iff.mp h
          intro k le env
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
            have : n ≠ 0 := by rintro rfl; cases h
            omega⟩
          exact quant_seen T false dom (wid_seen T h) q (k := k) (by omega) env
        · split at h
          · cases h
            rename_i dom
            obtain ⟨s, dom, checked⟩ := Option.bind_eq_some_iff.mp dom
            obtain ⟨u, checked, q⟩ := Option.bind_eq_some_iff.mp checked
            exact ordered_seen false dom (wid_seen T checked) q
          · intro k le env
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            exact Flat.seen false h (k := k) (by omega) env
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b e1 e2
      intro k le env
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have step : ∀ M e, eval (P M) (k + 1) e (fill M (.call f es)) =
          (evals (eval (P M) k e) (fills M es)).bind fun vs => eval (P M) k vs.reverse (fill M b) := fun M _ => eval_call (T.funcs M) (by first | exact e1 | exact e2)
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
    · split at h
      · cases h
        exact chk_shows T (by assumption)
      split at h
      · cases h
        rename_i ok
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact Availability.equality_seen T true left right (by omega) env
      · exact mapTest_seen T true h
    · split at h
      · cases h
        exact chk_shows T (by assumption)
      split at h
      · cases h
        rename_i ok
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact Availability.equality_seen T false left right (by omega) env
      · exact mapTest_seen T false h
    · split at h
      · cases h
        exact chk_shows T (by assumption)
      · split at h <;> try cases h
        split at h <;> cases h
        rename_i ok
        simp only [Bool.and_eq_true] at ok
        intro k le env
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact Availability.subset_seen T ok.1 ok.2.1 ok.2.2 (by omega) env
    · split at h
      · cases h
        exact chk_shows T (by assumption)
      · cases h
end

end F0.V11.Family
