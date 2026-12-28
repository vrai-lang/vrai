import SemValue

/-!
# Values of the v1.1 canonical semantics

Types live in the elaborated program, so a value carries no names. An atom is a constructor
index with no arguments, a struct or tuple is constructor 0 with its fields, `None` and `Some`
are constructors 0 and 1, and a map is the list of its key and value pairs. Sets, maps and
sequences are lists. Sets and maps are kept strictly ascending in `cmp`, which is the Rust
engine's order (`spock_engine/src/order.rs`): `false < true`, integers by number, constructors
by index then field by field, collections shorter first and then element by element.
-/

namespace F0.V11

inductive V where
  | bool (b : Bool)
  | int (z : Int)
  | con (tag : Nat) (args : List V)
  | list (elems : List V)

instance : Inhabited V := ⟨.bool false⟩

/-- The kernel evaluates `Nat.beq` and `Nat.ble` on literals directly. -/
def ncmp (a b : Nat) : Ordering :=
  match Nat.beq a b, Nat.ble a b with
  | true, _ => .eq
  | false, true => .lt
  | false, false => .gt

def icmp : Int → Int → Ordering
  | .ofNat a, .ofNat b => ncmp a b
  | .ofNat _, .negSucc _ => .gt
  | .negSucc _, .ofNat _ => .lt
  | .negSucc a, .negSucc b => ncmp b a

def bcmp : Bool → Bool → Ordering
  | false, false | true, true => .eq
  | false, true => .lt
  | true, false => .gt

mutual
def V.cmp : V → V → Ordering
  | .bool a, .bool b => bcmp a b
  | .bool _, _ => .lt
  | .int _, .bool _ => .gt
  | .int a, .int b => icmp a b
  | .int _, _ => .lt
  | .con _ _, .bool _ => .gt
  | .con _ _, .int _ => .gt
  | .con i as, .con j bs => (ncmp i j).then (cmpAll as bs)
  | .con _ _, .list _ => .lt
  | .list as, .list bs => (ncmp as.length bs.length).then (cmpAll as bs)
  | .list _, _ => .gt
def cmpAll : List V → List V → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (V.cmp a b).then (cmpAll as bs)
end

def V.same (a b : V) : Bool := match V.cmp a b with | .eq => true | _ => false

/-! ## The order is total and its equality is equality -/

theorem ncmp_eq {a b} : ncmp a b = .eq ↔ a = b := by
  unfold ncmp
  cases h : Nat.beq a b
  · have : a ≠ b := Nat.ne_of_beq_eq_false h
    cases Nat.ble a b <;> simp [this]
  · simp [Nat.eq_of_beq_eq_true h]

theorem ncmp_lt {a b} : ncmp a b = .lt ↔ a < b := by
  unfold ncmp
  cases h : Nat.beq a b
  · have ne : a ≠ b := Nat.ne_of_beq_eq_false h
    cases l : Nat.ble a b
    · have : ¬ a ≤ b := fun hh => by simp [Nat.ble_eq.mpr hh] at l
      simp; omega
    · have := Nat.ble_eq.mp l
      simp; omega
  · simp [Nat.eq_of_beq_eq_true h]

theorem ncmp_swap (a b) : (ncmp a b).swap = ncmp b a := by
  cases h : ncmp a b
  · have := ncmp_lt.mp h
    cases k : ncmp b a
    · have := ncmp_lt.mp k; omega
    · have := ncmp_eq.mp k; omega
    · rfl
  · rw [ncmp_eq.mp h]; exact (ncmp_eq.mpr rfl).symm
  · cases k : ncmp b a
    · rfl
    · rw [ncmp_eq.mp k, ncmp_eq.mpr rfl] at h; cases h
    · have h1 : ¬ a < b := fun x => by rw [ncmp_lt.mpr x] at h; cases h
      have h2 : ¬ b < a := fun x => by rw [ncmp_lt.mpr x] at k; cases k
      have h3 : a ≠ b := fun x => by rw [ncmp_eq.mpr x] at h; cases h
      omega

theorem icmp_eq {a b} : icmp a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [icmp, ncmp_eq]
  all_goals omega

theorem icmp_lt {a b} : icmp a b = .lt ↔ a < b := by
  cases a <;> cases b <;> simp [icmp, ncmp_lt] <;> omega

theorem icmp_swap (a b) : (icmp a b).swap = icmp b a := by
  cases a <;> cases b <;> simp [icmp, ncmp_swap]

theorem then_lt {a b : Ordering} : a.then b = .lt ↔ a = .lt ∨ a = .eq ∧ b = .lt := by
  cases a <;> simp [Ordering.then]

mutual
theorem cmp_eq : ∀ {a b : V}, V.cmp a b = .eq ↔ a = b
  | .bool a, b => by cases b <;> simp [V.cmp] ; rename_i b; cases a <;> cases b <;> simp [bcmp]
  | .int a, b => by cases b <;> simp [V.cmp, icmp_eq]
  | .con i as, b => by
    cases b <;> simp [V.cmp, ncmp_eq]
    intro _; exact cmpAll_eq
  | .list as, b => by
    cases b <;> simp [V.cmp, ncmp_eq]
    rename_i bs
    constructor
    · exact fun h => cmpAll_eq.mp h.2
    · exact fun h => ⟨by rw [h], cmpAll_eq.mpr h⟩
theorem cmpAll_eq : ∀ {as bs : List V}, cmpAll as bs = .eq ↔ as = bs
  | [], bs => by cases bs <;> simp [cmpAll]
  | a :: as, bs => by
    cases bs with
    | nil => simp [cmpAll]
    | cons b bs => simp [cmpAll, cmp_eq (a := a), cmpAll_eq (as := as)]
end

theorem same_iff {a b : V} : a.same b = true ↔ a = b := by
  unfold V.same
  rw [← cmp_eq]
  cases V.cmp a b <;> simp

instance : DecidableEq V := fun a b =>
  if h : a.same b = true then .isTrue (same_iff.mp h) else .isFalse fun e => h (same_iff.mpr e)

theorem cmp_refl (a : V) : V.cmp a a = .eq := cmp_eq.mpr rfl

theorem swap_then (a b : Ordering) : (a.then b).swap = a.swap.then b.swap := by
  cases a <;> rfl

mutual
theorem cmp_swap : ∀ a b : V, (V.cmp a b).swap = V.cmp b a
  | .bool a, b => by
    cases b <;> simp [V.cmp] ; rename_i b; cases a <;> cases b <;> rfl
  | .int a, b => by cases b <;> simp [V.cmp, icmp_swap]
  | .con i as, b => by cases b <;> simp [V.cmp, swap_then, ncmp_swap, cmpAll_swap as]
  | .list as, b => by cases b <;> simp [V.cmp, swap_then, ncmp_swap, cmpAll_swap as]
theorem cmpAll_swap : ∀ as bs : List V, (cmpAll as bs).swap = cmpAll bs as
  | [], bs => by cases bs <;> simp [cmpAll]
  | a :: as, bs => by
    cases bs <;> simp [cmpAll, swap_then, cmp_swap a, cmpAll_swap as]
end

theorem ncmp_trans {a b c} (h : ncmp a b = .lt) (k : ncmp b c = .lt) : ncmp a c = .lt :=
  ncmp_lt.mpr (Nat.lt_trans (ncmp_lt.mp h) (ncmp_lt.mp k))

mutual
theorem cmp_trans : ∀ {a b c : V}, V.cmp a b = .lt → V.cmp b c = .lt → V.cmp a c = .lt
  | .bool a, b, c, h, k => by
    cases b <;> cases c <;> simp_all [V.cmp]
    rename_i b c; cases a <;> cases b <;> cases c <;> simp_all [bcmp]
  | .int a, b, c, h, k => by
    cases b <;> cases c <;> simp_all [V.cmp, icmp_lt]
    exact Int.lt_trans h k
  | .con i as, b, c, h, k => by
    cases b <;> cases c <;> simp_all [V.cmp, then_lt]
    rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
    · exact .inl (ncmp_trans h k)
    · exact .inl (ncmp_eq.mp k ▸ h)
    · exact .inl (ncmp_eq.mp h ▸ k)
    · exact .inr ⟨ncmp_eq.mpr ((ncmp_eq.mp h).trans (ncmp_eq.mp k)), cmpAll_trans h' k'⟩
  | .list as, b, c, h, k => by
    cases b <;> cases c <;> simp_all [V.cmp, then_lt]
    rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
    · exact .inl (ncmp_trans h k)
    · exact .inl (ncmp_eq.mp k ▸ h)
    · exact .inl (ncmp_eq.mp h ▸ k)
    · exact .inr ⟨ncmp_eq.mpr ((ncmp_eq.mp h).trans (ncmp_eq.mp k)), cmpAll_trans h' k'⟩
theorem cmpAll_trans : ∀ {as bs cs : List V}, cmpAll as bs = .lt → cmpAll bs cs = .lt →
    cmpAll as cs = .lt
  | [], bs, cs, h, k => by cases bs <;> cases cs <;> simp_all [cmpAll]
  | a :: as, bs, cs, h, k => by
    cases bs <;> cases cs <;> simp_all [cmpAll, then_lt]
    rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
    · exact .inl (cmp_trans h k)
    · exact .inl (cmp_eq.mp k ▸ h)
    · exact .inl (cmp_eq.mp h ▸ k)
    · exact .inr ⟨cmp_eq.mpr ((cmp_eq.mp h).trans (cmp_eq.mp k)), cmpAll_trans h' k'⟩
end

/-! ## Sets -/

def mem (v : V) : List V → Bool
  | [] => false
  | w :: ws => match V.cmp v w with | .eq => true | _ => mem v ws

def insert (v : V) : List V → List V
  | [] => [v]
  | w :: ws => match V.cmp v w with
    | .lt => v :: w :: ws
    | .eq => w :: ws
    | .gt => w :: insert v ws

/-- The set of a list's elements: strictly ascending, so without duplicates. -/
def toSet : List V → List V
  | [] => []
  | v :: vs => insert v (toSet vs)

/-- Use the same right-to-left insertions without a stack frame per input. -/
private def toSetTR (vs : List V) : List V := vs.foldr insert []

@[csimp] private theorem toSet_eq_toSetTR : toSet = toSetTR := by
  funext vs
  unfold toSetTR
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [toSet, List.foldr_cons, ih]

def Ascending : List V → Prop
  | [] => True
  | v :: vs => (∀ w ∈ vs, V.cmp v w = .lt) ∧ Ascending vs

theorem mem_iff {v : V} : ∀ {xs}, mem v xs = true ↔ v ∈ xs
  | [] => by simp [mem]
  | w :: ws => by
    unfold mem
    cases h : V.cmp v w
    all_goals simp only [List.mem_cons, mem_iff (xs := ws)]
    · constructor
      · exact .inr
      · rintro (e | e)
        · rw [cmp_eq.mpr e] at h; cases h
        · exact e
    · simp [cmp_eq.mp h]
    · constructor
      · exact .inr
      · rintro (e | e)
        · rw [cmp_eq.mpr e] at h; cases h
        · exact e

theorem mem_insert {v x : V} : ∀ {xs}, x ∈ insert v xs ↔ x = v ∨ x ∈ xs
  | [] => by simp [insert]
  | w :: ws => by
    unfold insert
    cases h : V.cmp v w <;> simp only [List.mem_cons, mem_insert (xs := ws)]
    · rw [cmp_eq.mp h]; simp
    · constructor <;> (rintro (e | e | e) <;> simp [e])

theorem mem_toSet {x : V} : ∀ {xs}, x ∈ toSet xs ↔ x ∈ xs
  | [] => by simp [toSet]
  | v :: vs => by simp [toSet, mem_insert, mem_toSet (xs := vs)]

theorem insert_ascending {v : V} : ∀ {xs}, Ascending xs → Ascending (insert v xs)
  | [], _ => ⟨by simp, trivial⟩
  | w :: ws, ⟨h, k⟩ => by
    unfold insert
    cases e : V.cmp v w
    · refine ⟨?_, h, k⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact e
      · exact cmp_trans e (h x hx)
    · exact ⟨h, k⟩
    · refine ⟨?_, insert_ascending k⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [← cmp_swap, e]; rfl
      · exact h x hx

theorem toSet_ascending : ∀ xs, Ascending (toSet xs)
  | [] => trivial
  | _ :: vs => insert_ascending (toSet_ascending vs)

/-- Two ascending lists with the same elements are the same list, so equality of set values
is equality of sets. -/
theorem ascending_ext : ∀ {xs ys}, Ascending xs → Ascending ys → (∀ v, v ∈ xs ↔ v ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: xs, y :: ys, ⟨hx, sx⟩, ⟨hy, sy⟩, h => by
    have irr : ∀ v, V.cmp v v ≠ .lt := fun v e => by rw [cmp_refl] at e; cases e
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with e | m
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | n
        · exact e.symm
        · exact absurd (cmp_trans (hy x m) (hx y n)) (irr y)
    subst e
    congr 1
    refine ascending_ext sx sy fun v => ?_
    constructor
    · intro m
      rcases List.mem_cons.mp ((h v).mp (List.mem_cons_of_mem _ m)) with rfl | n
      · exact absurd (hx _ m) (irr _)
      · exact n
    · intro m
      rcases List.mem_cons.mp ((h v).mpr (List.mem_cons_of_mem _ m)) with rfl | n
      · exact absurd (hy _ m) (irr _)
      · exact n

theorem toSet_eq_iff {xs ys} : toSet xs = toSet ys ↔ ∀ v, v ∈ xs ↔ v ∈ ys := by
  constructor
  · exact fun h v => by rw [← mem_toSet, h, mem_toSet]
  · intro h
    exact ascending_ext (toSet_ascending _) (toSet_ascending _) fun v => by simp [mem_toSet, h]

theorem ascending_filter (p : V → Bool) : ∀ {xs}, Ascending xs → Ascending (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨h, k⟩ => by
    by_cases hp : p x
    · simp only [List.filter, hp]
      exact ⟨fun w hw => h w (List.mem_filter.mp hw).1, ascending_filter p k⟩
    · simp only [List.filter, hp]
      exact ascending_filter p k

/-- Keep the first occurrence of each value. -/
def dedup : List V → List V
  | [] => []
  | v :: vs => v :: (dedup vs).filter fun w => !v.same w

/-- The same first-occurrence order for a long list of repeated starts. -/
private def dedupTR (vs : List V) : List V :=
  vs.foldr (fun v rest => v :: rest.filter fun w => !v.same w) []

@[csimp] private theorem dedup_eq_dedupTR : dedup = dedupTR := by
  funext vs
  unfold dedupTR
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [dedup, List.foldr_cons, ih]

/-- The `k`-element subsets of an ascending list, in lexicographic order. -/
def ofSize : Nat → List V → List (List V)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (ofSize k xs).map (x :: ·) ++ ofSize (k + 1) xs

/-- Every subset, in the order of set values. -/
def subsets (xs : List V) : List V :=
  (List.range (xs.length + 1)).flatMap fun k => (ofSize k xs).map V.list

theorem mem_ofSize {ys : List V} : ∀ {k xs}, ys ∈ ofSize k xs ↔ ys.Sublist xs ∧ ys.length = k
  | 0, xs => by
    simp only [ofSize, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · exact fun h => List.length_eq_zero_iff.mp h.2
  | k + 1, [] => by
    simp only [ofSize, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro rfl; simp
  | k + 1, x :: xs => by
    simp only [ofSize, List.mem_append, List.mem_map, mem_ofSize (xs := xs), List.sublist_cons_iff]
    constructor
    · rintro (⟨zs, ⟨h, l⟩, rfl⟩ | ⟨h, l⟩)
      · exact ⟨.inr ⟨zs, rfl, h⟩, by simp [l]⟩
      · exact ⟨.inl h, l⟩
    · rintro ⟨h | ⟨zs, rfl, h⟩, l⟩
      · exact .inr ⟨h, l⟩
      · exact .inl ⟨zs, ⟨h, by simpa using l⟩, rfl⟩

theorem mem_subsets {ys xs : List V} : V.list ys ∈ subsets xs ↔ ys.Sublist xs := by
  simp only [subsets, List.mem_flatMap, List.mem_range, List.mem_map, V.list.injEq,
    exists_eq_right, mem_ofSize]
  constructor
  · exact fun ⟨_, _, h, _⟩ => h
  · exact fun h => ⟨_, Nat.lt_succ_of_le h.length_le, h, rfl⟩

/-- All choices of one element from each list, the last turning fastest. -/
def product : List (List V) → List (List V)
  | [] => [[]]
  | xs :: rest => let tails := product rest; xs.flatMap fun x => tails.map (x :: ·)

/-! ## Maps -/

def pairOf (k v : V) : V := .con 0 [k, v]

def find (k : V) : List V → Option V
  | .con _ [k', v] :: rest => match V.cmp k k' with | .eq => some v | _ => find k rest
  | _ => none

/-- Insert or replace. -/
def put (k v : V) : List V → List V
  | [] => [pairOf k v]
  | .con t [k', w] :: rest => match V.cmp k k' with
    | .lt => pairOf k v :: .con t [k', w] :: rest
    | .eq => pairOf k v :: rest
    | .gt => .con t [k', w] :: put k v rest
  | w :: rest => w :: put k v rest

theorem find_cons {x a b : V} {m} : find x (pairOf a b :: m) = if x = a then some b else find x m := by
  simp only [pairOf, find]
  by_cases h : x = a
  · simp [h, cmp_refl]
  · have : V.cmp x a ≠ .eq := fun c => h (cmp_eq.mp c)
    rw [ite_eq_right h]
    split <;> simp_all

theorem put_cons {k v a b : V} {m} : put k v (pairOf a b :: m) =
    match V.cmp k a with
    | .lt => pairOf k v :: pairOf a b :: m
    | .eq => pairOf k v :: m
    | .gt => pairOf a b :: put k v m := by
  simp only [pairOf, put]

/-- `put` is the update of a finite function. -/
theorem find_put {k v x : V} : ∀ {m : List V}, (∀ p ∈ m, ∃ a b, p = pairOf a b) →
    find x (put k v m) = if x = k then some v else find x m
  | [], _ => by simp only [put, find_cons]
  | p :: rest, h => by
    obtain ⟨a, b, rfl⟩ := h p (by simp)
    have tail := find_put (k := k) (v := v) (x := x) (m := rest)
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [put_cons]
    cases e : V.cmp k a
    · simp only [find_cons]
    · rw [cmp_eq.mp e]; simp only [find_cons]; split <;> rfl
    · have ne : a ≠ k := fun c => by rw [c, cmp_refl] at e; cases e
      simp only [find_cons, tail]
      split
      · rename_i xa; rw [ite_eq_right (xa ▸ ne)]
      · rfl

end F0.V11
