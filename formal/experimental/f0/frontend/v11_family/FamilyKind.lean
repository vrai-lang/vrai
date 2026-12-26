import FamilyWindow

/-!
# Kinds: what an expression can be, for any number of atoms

For a proof with `N` as a variable, nothing is listed. Every expression has a kind instead: a Boolean, one of so many constructors
without arguments, an atom, a map from all atoms, a record, or a variant with opaque fields. `kd` finds the kind of an expression from its text, and
refuses all that has none. An expression with a kind has a value of that kind for every `N`. It has no fault and no gap
(`kd_sound`).

The first argument of `kd` after the functions is fuel for the check. The evaluator needs at most four times as much.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

inductive Kd where
  | bool
  /-- One of the first `size` constructors, none of which has an argument. -/
  | enum (size : Nat)
  | name
  | map (k : Kd)
  | struct (ks : List Kd)
  /-- Any constructor. No assumption about the tag, arity or field values. -/
  | variant

mutual
def Is (N : Nat) : Kd → V → Prop
  | .bool, v => ∃ b, v = .bool b
  | .enum c, v => ∃ t, t < c ∧ v = .con t []
  | .name, v => ∃ i, i < N ∧ v = atomV i
  | .map k, v => ∃ g, v = .list (tab N g) ∧ ∀ i, i < N → Is N k (g i)
  | .struct ks, v => ∃ vs, v = .con 0 vs ∧ IsAll N ks vs
  | .variant, v => ∃ t vs, v = .con t vs
def IsAll (N : Nat) : List Kd → List V → Prop
  | [], vs => vs = []
  | k :: ks, vs => ∃ v ws, vs = v :: ws ∧ Is N k v ∧ IsAll N ks ws
end

mutual
/-- The least kind that has the values of both. -/
def Kd.join : Kd → Kd → Option Kd
  | .bool, .bool => some .bool
  | .enum a, .enum b => some (.enum (max a b))
  | .name, .name => some .name
  | .map a, .map b => (a.join b).map .map
  | .struct a, .struct b => (Kd.joins a b).map .struct
  | .variant, .variant | .variant, .enum _ | .variant, .struct _
  | .enum _, .variant | .struct _, .variant
  | .enum _, .struct _ | .struct _, .enum _ => some .variant
  | _, _ => none
def Kd.joins : List Kd → List Kd → Option (List Kd)
  | [], [] => some []
  | a :: xs, b :: ys => match a.join b, Kd.joins xs ys with
    | some c, some cs => some (c :: cs)
    | _, _ => none
  | _, _ => none
end

mutual
/-- Every value of the first kind is one of the second. -/
def Kd.le : Kd → Kd → Bool
  | .bool, .bool | .name, .name => true
  | .enum a, .enum b => Nat.ble a b
  | .map a, .map b => a.le b
  | .struct a, .struct b => Kd.les a b
  | .enum _, .variant | .struct _, .variant | .variant, .variant => true
  | _, _ => false
def Kd.les : List Kd → List Kd → Bool
  | [], [] => true
  | a :: xs, b :: ys => a.le b && Kd.les xs ys
  | _, _ => false
end

theorem enum_variant {N c v} : Is N (.enum c) v → Is N .variant v := by
  rintro ⟨t, _, rfl⟩
  exact ⟨t, [], rfl⟩

theorem struct_variant {N ks v} : Is N (.struct ks) v → Is N .variant v := by
  rintro ⟨vs, rfl, _⟩
  exact ⟨0, vs, rfl⟩

mutual
theorem is_le {N} : ∀ {a b : Kd} {v}, a.le b = true → Is N a v → Is N b v
  | .bool, b, _, h, i => by cases b <;> first | exact i | cases h
  | .name, b, _, h, i => by cases b <;> first | exact i | cases h
  | .enum a, b, _, h, i => by
    cases b <;> try cases h
    case variant => exact enum_variant i
    obtain ⟨t, l, rfl⟩ := i
    exact ⟨t, Nat.lt_of_lt_of_le l (Nat.ble_eq.mp h), rfl⟩
  | .map a, b, _, h, i => by
    cases b <;> try cases h
    obtain ⟨g, rfl, i⟩ := i
    exact ⟨g, rfl, fun j l => is_le (a := a) h (i j l)⟩
  | .struct a, b, _, h, i => by
    cases b <;> try cases h
    case variant => exact struct_variant i
    obtain ⟨vs, rfl, i⟩ := i
    exact ⟨vs, rfl, isAll_le (xs := a) h i⟩
  | .variant, b, _, h, i => by cases b <;> first | exact i | cases h
theorem isAll_le {N} : ∀ {xs ys : List Kd} {vs}, Kd.les xs ys = true → IsAll N xs vs → IsAll N ys vs
  | [], ys, _, h, i => by cases ys <;> first | exact i | cases h
  | a :: xs, ys, _, h, i => by
    cases ys <;> try cases h
    obtain ⟨v, ws, rfl, i, j⟩ := i
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨v, ws, rfl, is_le (a := a) h.1 i, isAll_le (xs := xs) h.2 j⟩
end

mutual
theorem is_join {N} : ∀ {a b c : Kd} {v}, a.join b = some c → (Is N a v → Is N c v) ∧ (Is N b v → Is N c v)
  | .bool, b, _, _, h => by cases b <;> cases h; exact ⟨id, id⟩
  | .name, b, _, _, h => by cases b <;> cases h; exact ⟨id, id⟩
  | .enum a, b, _, _, h => by
    cases b <;> cases h
    case struct => exact ⟨enum_variant, struct_variant⟩
    case variant => exact ⟨enum_variant, id⟩
    constructor
    · rintro ⟨t, l, rfl⟩; exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, l, rfl⟩; exact ⟨t, by omega, rfl⟩
  | .map a, b, _, _, h => by
    cases b <;> try cases h
    obtain ⟨c, k, rfl⟩ := Option.map_eq_some_iff.mp h
    constructor
    · rintro ⟨g, rfl, i⟩; exact ⟨g, rfl, fun j l => (is_join (a := a) k).1 (i j l)⟩
    · rintro ⟨g, rfl, i⟩; exact ⟨g, rfl, fun j l => (is_join (a := a) k).2 (i j l)⟩
  | .struct a, b, _, _, h => by
    cases b <;> try cases h
    case enum => exact ⟨struct_variant, enum_variant⟩
    case variant => exact ⟨struct_variant, id⟩
    obtain ⟨c, k, rfl⟩ := Option.map_eq_some_iff.mp h
    constructor
    · rintro ⟨vs, rfl, i⟩; exact ⟨vs, rfl, (isAll_join (xs := a) k).1 i⟩
    · rintro ⟨vs, rfl, i⟩; exact ⟨vs, rfl, (isAll_join (xs := a) k).2 i⟩
  | .variant, b, _, _, h => by
    cases b <;> cases h
    · exact ⟨id, enum_variant⟩
    · exact ⟨id, struct_variant⟩
    · exact ⟨id, id⟩
theorem isAll_join {N} : ∀ {xs ys cs : List Kd} {vs}, Kd.joins xs ys = some cs →
    (IsAll N xs vs → IsAll N cs vs) ∧ (IsAll N ys vs → IsAll N cs vs)
  | [], ys, _, _, h => by cases ys <;> cases h; exact ⟨id, id⟩
  | a :: xs, ys, _, _, h => by
    cases ys <;> try cases h
    unfold Kd.joins at h
    split at h <;> cases h
    rename_i e1 e2
    constructor
    · rintro ⟨v, ws, rfl, i, j⟩; exact ⟨v, ws, rfl, (is_join (a := a) e1).1 i, (isAll_join (xs := xs) e2).1 j⟩
    · rintro ⟨v, ws, rfl, i, j⟩; exact ⟨v, ws, rfl, (is_join (a := a) e1).2 i, (isAll_join (xs := xs) e2).2 j⟩
end

theorem isAll_nth {N} : ∀ {ks : List Kd} {vs i k}, IsAll N ks vs → nth ks i = some k → ∃ v, nth vs i = some v ∧ Is N k v
  | [], _, _, _, _, e => by cases e
  | _ :: _, _, 0, _, h, e => by
    obtain ⟨v, ws, rfl, i, _⟩ := h
    cases e
    exact ⟨v, rfl, i⟩
  | _ :: ks, _, i + 1, _, h, e => by
    obtain ⟨v, ws, rfl, _, h⟩ := h
    exact isAll_nth (ks := ks) (i := i) h e

theorem isAll_append {N} : ∀ {xs ys : List Kd} {vs ws}, IsAll N xs vs → IsAll N ys ws → IsAll N (xs ++ ys) (vs ++ ws)
  | [], _, _, _, h, k => by cases h; exact k
  | _ :: xs, _, _, _, h, k => by
    obtain ⟨v, vs, rfl, i, h⟩ := h
    exact ⟨v, _, rfl, i, isAll_append (xs := xs) h k⟩

theorem isAll_reverse {N} : ∀ {ks : List Kd} {vs}, IsAll N ks vs → IsAll N ks.reverse vs.reverse
  | [], _, h => by cases h; rfl
  | k :: ks, _, h => by
    obtain ⟨v, vs, rfl, i, h⟩ := h
    simp only [List.reverse_cons]
    exact isAll_append (isAll_reverse (ks := ks) h) ⟨v, [], rfl, i, rfl⟩

/-! ## Finding the kind -/

def kds (f : Core → Option Kd) : List Core → Option (List Kd)
  | [] => some []
  | e :: es => match f e, kds f es with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- `f` is for the operands, and `g` for the values of a map, which is made for each atom. -/
def kdOp (f g : Core → Option Kd) (o : Op) (es : List Core) : Option Kd := match o, es with
  | .not, [a] => match f a with
    | some .bool => some .bool
    | _ => none
  | .eq, [a, b] | .ne, [a, b] => match f a, f b with
    | some _, some _ => some .bool
    | _, _ => none
  | .mem, [a, .lit (.list _)] => (f a).map fun _ => .bool
  | .proj i, [a] => match f a with
    | some (.struct ks) => nth ks i
    | _ => none
  | .get, [m, a] => match f m, f a with
    | some (.map k), some .name => some k
    | _, _ => none
  | .put, [m, a, x] => match f m, f a, f x with
    | some (.map k), some .name, some k' => (k.join k').map .map
    | _, _, _ => none
  | .toMap, [.collect everyAtom (.list [.con 0 [.var 0, b]])] => (g b).map .map
  | _, _ => none

def kd (fs : List Core) : Nat → List Kd → Core → Option Kd
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .lit (.bool _) => some .bool
    | .lit (.con t []) | .con t [] => some (.enum (t + 1))
    | .var i => nth Γ i
    | .con 0 (e :: es) => (kds (kd fs n Γ) (e :: es)).map .struct
    | .lit (.con _ (_ :: _)) => some .variant
    | .con _ (e :: es) => (kds (kd fs n Γ) (e :: es)).map fun _ => .variant
    | .ite c a b => match kd fs n Γ c, kd fs n Γ a, kd fs n Γ b with
      | some .bool, some a, some b => a.join b
      | _, _, _ => none
    | .let_ a b => match kd fs n Γ a with
      | some k => kd fs n (k :: Γ) b
      | none => none
    | .call f es => match kds (kd fs n Γ) es, nth fs f with
      | some ks, some b => kd fs n ks.reverse b
      | _, _ => none
    | .all everyAtom b | .exists_ everyAtom b => match kd fs n (.name :: Γ) b with
      | some .bool => some .bool
      | _ => none
    | .op o es => kdOp (kd fs n Γ) (kd fs n (.name :: Γ)) o es
    | _ => none

/-! ## It is sound -/

/-- The result has this property. Only if `b` is false may there be a fault or a gap. -/
def Gives {α} (b : Prop) (Q : α → Prop) : Res α → Prop
  | .ok a => Q a
  | _ => ¬b

theorem Gives.bind {α β} {b c : Prop} {Q : α → Prop} {R : β → Prop} {r : Res α} {f : α → Res β} (h : Gives b Q r)
    (le : c → b) (k : ∀ a, Q a → Gives c R (f a)) : Gives c R (r.bind f) := by
  cases r with
  | ok a => exact k a h
  | _ => exact fun x => h (le x)

theorem Gives.mono {α} {b c : Prop} {Q R : α → Prop} {r : Res α} (h : Gives b Q r) (le : c → b) (k : ∀ a, Q a → R a) :
    Gives c R r := by
  cases r with
  | ok a => exact k a h
  | _ => exact fun x => h (le x)

/-- A quantifier over all atoms whose body gives a Boolean for each. -/
theorem quant_gives {b : Bool} {c : Prop} {N : Nat} {f : V → Res V} (h : ∀ i, i < N → Gives c (Is N .bool) (f (atomV i))) :
    Gives c (Is N .bool) (quant b f (atoms N)) := by
  rw [atoms_range]
  rcases quant_atoms (b := b) (f := f) N 0 with ⟨e, _⟩ | ⟨i, _, l, _, _, e⟩
  · rw [e]; exact ⟨_, rfl⟩
  · rw [e]
    have := h i (by omega)
    generalize f (atomV i) = r at this ⊢
    cases r with
    | ok v => obtain ⟨b, rfl⟩ := this; exact ⟨b, rfl⟩
    | _ => exact this

/-- Entries made for each atom: all of them, or a result that is no list. -/
theorem gather_or {f : V → Res V} {h : Nat → Res V} (step : ∀ i, f (atomV i) = (h i).bind fun w => .ok (.list [pairOf (atomV i) w])) :
    ∀ n a, (∃ g : Nat → V, (∀ i, a ≤ i → i < a + n → h i = .ok (g i)) ∧ gather f ((List.range' a n).map atomV) = .ok (tabFrom a n g)) ∨
      ((∃ i, a ≤ i ∧ i < a + n ∧ ∀ w, h i ≠ .ok w) ∧ ∀ ws, gather f ((List.range' a n).map atomV) ≠ .ok ws)
  | 0, a => .inl ⟨fun _ => .bool true, fun i x y => by omega, rfl⟩
  | n + 1, a => by
    simp only [List.range'_succ, List.map_cons, gather, step a]
    cases e : h a with
    | ok w =>
      rcases gather_or step n (a + 1) with ⟨g, all, eq⟩ | ⟨⟨i, x, y, no⟩, none⟩
      · refine .inl ⟨fun i => if i = a then w else g i, fun i x y => ?_, ?_⟩
        · dsimp only
          split
          · rename_i c; rw [c, e]
          · exact all i (by omega) (by omega)
        · simp only [Res.bind, eq, tabFrom, List.range'_succ, List.map_cons, ite_true]
          congr 1
          simp only [List.singleton_append]
          congr 1
          exact List.map_congr_left fun i m => by rw [ite_eq_right (by have := (List.mem_range'_1.mp m).1; omega)]
      · refine .inr ⟨⟨i, by omega, by omega, no⟩, fun ws => ?_⟩
        simp only [Res.bind]
        cases k : gather f ((List.range' (a + 1) n).map atomV) with
        | ok ys => exact absurd k (none ys)
        | _ => exact fun c => by cases c
    | fault => exact .inr ⟨⟨a, by omega, by omega, fun w c => by rw [e] at c; cases c⟩, fun ws c => by simp [Res.bind] at c⟩
    | gap => exact .inr ⟨⟨a, by omega, by omega, fun w c => by rw [e] at c; cases c⟩, fun ws c => by simp [Res.bind] at c⟩

theorem eval_op {p : Prog} {n env o es} : eval p (n + 1) env (.op o es) = (evals (eval p n env) es).bind (apply o) := rfl
theorem eval_con {p : Prog} {n env t es} : eval p (n + 1) env (.con t es) = (evals (eval p n env) es).bind fun vs => .ok (.con t vs) := rfl
theorem eval_list {p : Prog} {n env es} : eval p (n + 1) env (.list es) = (evals (eval p n env) es).bind fun vs => .ok (.list vs) := rfl

/-- A map made for all atoms has the value of its body at each. -/
theorem made_map {p : Prog} {N k env body} :
    (∃ g, (∀ i, i < N → eval p k (atomV i :: env) body = .ok (g i)) ∧
      eval p (k + 4) env (.op .toMap [.collect (.lit (.list (atoms N))) (.list [.con 0 [.var 0, body]])]) = .ok (.list (tab N g))) ∨
    ((∃ i, i < N ∧ ∀ w, eval p k (atomV i :: env) body ≠ .ok w) ∧
      ∀ w, eval p (k + 4) env (.op .toMap [.collect (.lit (.list (atoms N))) (.list [.con 0 [.var 0, body]])]) ≠ .ok w) := by
  have step : ∀ i, eval p (k + 2) (atomV i :: env) (.list [.con 0 [.var 0, body]]) =
      (eval p k (atomV i :: env) body).bind fun w => .ok (.list [pairOf (atomV i) w]) := fun i => by
    cases k with
    | zero => rfl
    | succ k =>
      have zero : eval p (k + 1) (atomV i :: env) (.var 0) = .ok (atomV i) := rfl
      rw [eval_list, evals_cons, eval_con, evals_cons, evals_cons, zero]
      cases eval p (k + 1) (atomV i :: env) body <;> rfl
  have whole : eval p (k + 4) env (.op .toMap [.collect (.lit (.list (atoms N))) (.list [.con 0 [.var 0, body]])]) =
      (((gather (fun v => eval p (k + 2) (v :: env) (.list [.con 0 [.var 0, body]])) (atoms N)).bind fun xs => .ok (.list xs)).bind
        fun v => .ok [v]).bind (apply .toMap) := by
    change (evals (eval p (k + 3) env) [_]).bind _ = _
    rw [evals_cons]
    rfl
  rw [whole, atoms_range]
  rcases gather_or (f := fun v => eval p (k + 2) (v :: env) (.list [.con 0 [.var 0, body]]))
    (h := fun i => eval p k (atomV i :: env) body) step N 0 with ⟨g, all, eq⟩ | ⟨⟨i, _, l, no⟩, none⟩
  · refine .inl ⟨g, fun i l => all i (by omega) (by omega), ?_⟩
    rw [eq, tab_from]
    change (buildMap _).bind _ = _
    rw [buildMap_tab]
    rfl
  · refine .inr ⟨⟨i, by omega, no⟩, fun w => ?_⟩
    cases k : gather (fun v => eval p (k + 2) (v :: env) (.list [.con 0 [.var 0, body]])) ((List.range' 0 N).map atomV) with
    | ok ys => exact absurd k (none ys)
    | _ => exact fun c => by cases c

theorem kds_gives {N : Nat} {c : Prop} {Γ' : Core → Option Kd} {f : Core → Res V} (h : ∀ e k, Γ' e = some k → Gives c (Is N k) (f (fill N e))) :
    ∀ {es ks}, kds Γ' es = some ks → Gives c (IsAll N ks) (evals f (fills N es))
  | [], _, e => by cases e; rfl
  | e :: es, _, q => by
    unfold kds at q
    split at q <;> cases q
    rename_i e1 e2
    simp only [fills, evals_cons]
    refine (h e _ e1).bind id fun v i => ?_
    exact (kds_gives h e2).bind id fun vs j => ⟨v, vs, rfl, i, j⟩

theorem on_bool {α} {c : Prop} {N : Nat} {r : Res V} {yes no : Unit → α} {fault gap} {Q : α → Prop} (h : Gives c (Is N .bool) r)
    (a : Q (yes ())) (b : Q (no ())) (f : ¬c → Q fault) (g : ¬c → ∀ x, Q (gap x)) : Q (onBool r yes no fault gap) := by
  cases r with
  | ok v => obtain ⟨b, rfl⟩ := h; cases b <;> assumption
  | fault => exact f h
  | gap x => exact g h x

variable {p : Prog} {fs : List Core} {N : Nat}

theorem kd_sound (T : p.funcs = fills N fs) : ∀ n {Γ e K}, kd fs n Γ e = some K → ∀ k env, IsAll N Γ env →
    Gives (4 * n ≤ k) (Is N K) (eval p k env (fill N e))
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, e, K, h => by
    intro k env R
    cases k with
    | zero => exact fun c => by omega
    | succ k =>
    have see : ∀ {e K}, kd fs n Γ e = some K → Gives (4 * (n + 1) ≤ k + 1) (Is N K) (eval p k env (fill N e)) :=
      fun h => (kd_sound T n h k env R).mono (by omega) fun _ => id
    have under : ∀ {e K}, kd fs n (.name :: Γ) e = some K → ∀ i, i < N →
        Gives (4 * (n + 1) ≤ k + 1) (Is N K) (eval p k (atomV i :: env) (fill N e)) :=
      fun h i l => (kd_sound T n h k (atomV i :: env) ⟨_, _, rfl, ⟨i, l, rfl⟩, R⟩).mono (by omega) fun _ => id
    unfold kd at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, Nat.lt_succ_self _, rfl⟩
    · cases h; exact ⟨_, Nat.lt_succ_self _, rfl⟩
    · obtain ⟨v, e, i⟩ := isAll_nth R h
      simp only [fill, evalAt, evalStep, evLocal, e]
      exact i
    · obtain ⟨ks, h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fill, evalAt, evalStep]
      exact (kds_gives (f := eval p k env) (fun e K h => see h) h').bind id fun vs i => ⟨vs, rfl, i⟩
    · cases h; exact ⟨_, _, rfl⟩
    · obtain ⟨ks, h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fill, evalAt, evalStep]
      exact (kds_gives (f := eval p k env) (fun e K h => see h) h').bind id fun vs _ => ⟨_, vs, rfl⟩
    · split at h <;> try cases h
      rename_i e1 e2 e3
      simp only [fill, evalAt, evalStep]
      exact on_bool (Q := Gives _ (Is N K)) (see e1) ((see e2).mono id fun _ => (is_join h).1) ((see e3).mono id fun _ => (is_join h).2)
        id fun c _ => c
    · split at h <;> try cases h
      rename_i e1
      simp only [fill, evalAt, evalStep]
      refine (see e1).bind id fun v i => ?_
      exact (kd_sound T n h k (v :: env) ⟨v, env, rfl, i, R⟩).mono (by omega) fun _ => id
    · split at h <;> try cases h
      rename_i e1 e2
      simp only [fill, evalAt, evalStep, evCall, T, nth_fills e2]
      refine (kds_gives (f := eval p k env) (fun e K h => see h) e1).bind id fun vs i => ?_
      rw [frame_eq, List.append_nil]
      exact (kd_sound T n h k vs.reverse (isAll_reverse i)).mono (by omega) fun _ => id
    · split at h <;> cases h
      rename_i e1
      have : 0 < n := by cases n with | zero => cases e1 | succ => omega
      cases k with
      | zero => exact fun c => by omega
      | succ k => exact quant_gives (b := true) (under e1)
    · split at h <;> cases h
      rename_i e1
      have : 0 < n := by cases n with | zero => cases e1 | succ => omega
      cases k with
      | zero => exact fun c => by omega
      | succ k => exact quant_gives (b := false) (under e1)
    · rename_i o es
      have args : ∀ {es ks}, kds (kd fs n Γ) es = some ks → Gives (4 * (n + 1) ≤ k + 1) (IsAll N ks) (evals (eval p k env) (fills N es)) :=
        fun h => kds_gives (fun e K h => see h) h
      unfold kdOp at h
      split at h
      · split at h <;> cases h
        rename_i a _ e1
        refine (args (es := [a]) (ks := [.bool]) (by simp only [kds, e1])).bind id ?_
        rintro _ ⟨_, _, rfl, ⟨b, rfl⟩, rfl⟩
        exact ⟨!b, rfl⟩
      · split at h <;> cases h
        rename_i a b _ _ k1 k2 e1 e2
        refine (args (es := [a, b]) (ks := [k1, k2]) (by simp only [kds, e1, e2])).bind id ?_
        rintro _ ⟨v, _, rfl, _, w, _, rfl, _, rfl⟩
        exact ⟨_, rfl⟩
      · split at h <;> cases h
        rename_i a b _ _ k1 k2 e1 e2
        refine (args (es := [a, b]) (ks := [k1, k2]) (by simp only [kds, e1, e2])).bind id ?_
        rintro _ ⟨v, _, rfl, _, w, _, rfl, _, rfl⟩
        exact ⟨_, rfl⟩
      · rename_i a vs
        obtain ⟨k1, e1, rfl⟩ := Option.map_eq_some_iff.mp h
        have pos : 0 < n := by cases n with | zero => cases e1 | succ => omega
        cases k with
        | zero => exact fun c => by omega
        | succ k =>
        have lit : eval p (k + 1) env (fill N (.lit (.list vs))) = .ok (.list vs) := rfl
        simp only [fill, fills, eval_op, evals_cons]
        refine ((see e1).bind id fun v i => ?_ : Gives _ (fun ws => ∃ v, ws = [v, .list vs]) _).bind id ?_
        · exact ⟨v, rfl⟩
        · rintro _ ⟨v, rfl⟩
          exact ⟨_, rfl⟩
      · rename_i i a
        split at h <;> try cases h
        rename_i ks e1
        refine (args (es := [a]) (ks := [.struct ks]) (by simp only [kds, e1])).bind id ?_
        rintro _ ⟨_, _, rfl, ⟨vs, rfl, all⟩, rfl⟩
        obtain ⟨v, e, i⟩ := isAll_nth all h
        simp only [apply, opProj, e]
        exact i
      · rename_i m a
        split at h <;> cases h
        rename_i k1 e1 e2
        refine (args (es := [m, a]) (ks := [.map K, .name]) (by simp only [kds, e1, e2])).bind id ?_
        rintro _ ⟨_, _, rfl, ⟨g, rfl, all⟩, _, _, rfl, ⟨i, l, rfl⟩, rfl⟩
        simp only [apply, opListWith, tab_from, find_tab (Nat.zero_le i) (by omega : i < 0 + N)]
        exact all i l
      · rename_i m a x
        split at h <;> try cases h
        rename_i k1 k2 e1 e2 e3
        obtain ⟨c, j, rfl⟩ := Option.map_eq_some_iff.mp h
        refine (args (es := [m, a, x]) (ks := [.map k1, .name, k2]) (by simp only [kds, e1, e2, e3])).bind id ?_
        rintro _ ⟨_, _, rfl, ⟨g, rfl, all⟩, _, _, rfl, ⟨i, l, rfl⟩, w, _, rfl, hw, rfl⟩
        simp only [apply, opPut, tab_from, put_tab (Nat.zero_le i) (by omega : i < 0 + N)]
        refine ⟨_, by rw [tab_from], fun q l => ?_⟩
        unfold upd
        split
        · exact (is_join j).2 hw
        · exact (is_join j).1 (all q l)
      · rename_i b
        obtain ⟨k1, e1, rfl⟩ := Option.map_eq_some_iff.mp h
        have pos : 0 < n := by cases n with | zero => cases e1 | succ => omega
        have short : k < 3 ∨ ∃ j, k = j + 3 := by
          rcases Nat.lt_or_ge k 3 with h | h
          · exact .inl h
          · exact .inr ⟨k - 3, by omega⟩
        simp only [fill, fills]
        rcases short with short | ⟨j, rfl⟩
        · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          have low : ¬ 4 * (n + 1) ≤ k + 1 := by omega
          rcases this with rfl | rfl | rfl
          · exact low
          · exact low
          · cases N with
            | zero => exact ⟨fun _ => .bool true, rfl, fun i l => by omega⟩
            | succ N =>
              rw [atoms_range, List.range'_succ]
              exact low
        · have body := fun i l => kd_sound T n e1 j (atomV i :: env) ⟨_, _, rfl, ⟨i, l, rfl⟩, R⟩
          rcases made_map (p := p) (N := N) (k := j) (env := env) (body := fill N b) with ⟨g, all, e⟩ | ⟨⟨i, l, no⟩, none⟩
          · rw [e]
            refine ⟨g, rfl, fun i l => ?_⟩
            have := body i l
            rw [all i l] at this
            exact this
          · have := body i l
            generalize eval p j (atomV i :: env) (fill N b) = r at this no
            have : ¬ 4 * (n + 1) ≤ j + 3 + 1 := fun c => by
              cases r with
              | ok w => exact no w rfl
              | _ => exact this (by omega)
            generalize eval p (j + 4) env _ = r at none ⊢
            cases r with
            | ok w => exact absurd rfl (none w)
            | _ => exact this
      · cases h
    · cases h

end F0.V11.Family
