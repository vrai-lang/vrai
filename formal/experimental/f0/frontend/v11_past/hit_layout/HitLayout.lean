import V11Assume

/-!
# Declared history carrier types before range erasure (F0027)

The caller supplies the model's V11 environment after handler substitution
and its state owner. Keep the whole unprojected table, including the
receiver's payload types. Only its range projection belongs in the loader.
These statements establish no source admission, value typing or goal truth.
-/

namespace F0.V11.HitLayout
open Surface

/-- The same signature traversal as the first step of defsOf. -/
def rawRow (env : Env) (i : Nat) : M (List (List Ty)) := do
  pure ((← signature env i).map (·.map (·.2)))

def rawDefs (env : Env) : M Defs :=
  (List.range env.decls.length).mapM (rawRow env)

def project (raw : Defs) : Defs :=
  raw.map (·.map (·.map (erase raw depth)))

structure Layout where
  index : Nat
  source : List FieldDecl
  fields : List (String × Ty)
  raw : Defs

def Layout.types (l : Layout) : List Ty := l.fields.map (·.2)

/-- Use the loader's ambiguity check before its first-match lookup.
Keep the written fields for an independent statement about the slot. -/
def recover (env : Env) (owner : String) : Option Layout :=
  if unambiguous env then
    match declAt env owner with
    | some i =>
      match env.decls[i]? with
      | some (name, .struct fs) =>
        if name = owner then
          match fieldTypes env fs, rawDefs env with
          | .ok fields, .ok raw => some ⟨i, fs, fields, raw⟩
          | _, _ => none
        else none
      | _ => none
    | none => none
  else none

/-- A successful traversal preserves the index in both directions. -/
theorem mapM_at {α β} {f : α → M β} : ∀ {xs : List α} {ys}, xs.mapM f = .ok ys →
    ∀ i : Nat, (xs[i]? = none ∧ ys[i]? = none) ∨
      ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ f x = .ok y
  | [], _, h, _ => by cases h; exact .inl ⟨rfl, rfl⟩
  | x :: xs, _, h, i => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i y one
    split at h <;> try contradiction
    rename_i zs more
    cases h
    cases i with
    | zero => exact .inr ⟨x, y, rfl, rfl, one⟩
    | succ j => simpa only [List.getElem?_cons_succ] using mapM_at more j

variable {env : Env} {owner : String} {l : Layout}

theorem recovered (h : recover env owner = some l) :
    unambiguous env = true ∧ declAt env owner = some l.index ∧
    env.decls[l.index]? = some (owner, .struct l.source) ∧
    fieldTypes env l.source = .ok l.fields ∧ rawDefs env = .ok l.raw := by
  unfold recover at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i same
  subst owner
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩

theorem signature_at (h : recover env owner = some l) :
    signature env l.index = .ok [l.fields] := by
  obtain ⟨_, _, atIndex, fields, _⟩ := recovered h
  have d : decl env l.index = .ok (.struct l.source) := by
    simp only [decl, nth_eq, atIndex, Pure.pure, Except.pure]
  simp only [signature, d, fields, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The raw row contains exactly the recovered field types in order.
Erasure projects the entire table to the loader's result, including this row. -/
theorem projection (h : recover env owner = some l) :
    l.raw[l.index]? = some [l.types] ∧ defsOf env = .ok (project l.raw) ∧
    (project l.raw)[l.index]? = some [l.types.map (erase l.raw depth)] := by
  obtain ⟨_, _, atIndex, _, raw⟩ := recovered h
  have lt := (List.getElem?_eq_some_iff.mp atIndex).1
  have row : rawRow env l.index = .ok [l.types] := by
    simp only [rawRow, signature_at h, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.map_cons, List.map_nil, Layout.types]
  have here : l.raw[l.index]? = some [l.types] := by
    unfold rawDefs at raw
    rcases mapM_at raw l.index with ⟨absent, _⟩ | ⟨i, r, pos, got, e⟩
    · rw [List.getElem?_range lt] at absent
      cases absent
    · rw [List.getElem?_range lt] at pos
      cases pos
      rw [row] at e
      cases e
      exact got
  refine ⟨here, ?_, ?_⟩
  · exact congrArg (fun m : M Defs => m >>= fun ds => pure (project ds)) raw
  · simp only [project, List.getElem?_map, here, Option.map_some, List.map_cons, List.map_nil]

/-- Equality of tuple components in the bounded V11 type comparison. -/
theorem zip_exact {n : Nat} (ih : ∀ a b, sameTy n a b = true → a = b) :
    ∀ (xs ys : List Ty), xs.length = ys.length →
      ((xs.zip ys).all fun (a, b) => sameTy n a b) = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len
  | x :: xs, y :: ys, len, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact congr (congrArg List.cons (ih x y h.1)) (zip_exact ih xs ys (Nat.succ.inj len) h.2)

theorem int_exact {a b} (h : isame a b = true) : a = b := by
  unfold isame at h
  split at h
  · exact icmp_eq.mp (by assumption)
  · cases h

set_option maxHeartbeats 4000000 in
/-- In particular, sharing an erased representation or being compatible
integer types is insufficient. The key must have exactly the requested type. -/
theorem type_exact (n : Nat) : ∀ a b, sameTy n a b = true → a = b := by
  induction n with
  | zero => intro a b h; cases h
  | succ n ih =>
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals try exact False.elim (Bool.false_ne_true h)
    all_goals simp only [sameTy] at h
    all_goals
      first
      | exact congr (congrArg Ty.range (int_exact (Bool.and_eq_true_iff.mp h).1))
          (int_exact (Bool.and_eq_true_iff.mp h).2)
      | exact congr (congrArg Ty.bits (eq_of_beq (Bool.and_eq_true_iff.mp h).1))
          (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2)
      | exact congrArg Ty.float (Nat.eq_of_beq_eq_true h)
      | exact congrArg Ty.data (Nat.eq_of_beq_eq_true h)
      | exact congrArg Ty.opt (ih _ _ h)
      | exact congrArg Ty.set (ih _ _ h)
      | exact congrArg Ty.seq (ih _ _ h)
      | exact congr (congrArg Ty.res (ih _ _ (Bool.and_eq_true_iff.mp h).1))
          (ih _ _ (Bool.and_eq_true_iff.mp h).2)
      | exact congr (congrArg Ty.map (ih _ _ (Bool.and_eq_true_iff.mp h).1))
          (ih _ _ (Bool.and_eq_true_iff.mp h).2)
      | exact congrArg Ty.tuple (zip_exact ih _ _
          (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).1) (Bool.and_eq_true_iff.mp h).2)

/-- An absent key type requests a direct handler. A present key type
requests one map layer with the same concrete handler as its value. -/
def expected (receiver : Nat) : Option Ty → Ty
  | none => .data receiver
  | some k => .map k (.data receiver)

def check (env : Env) (owner : String) (slot : Nat) (name : String)
    (receiver : Nat) (key : Option Ty) : Option Layout :=
  match recover env owner with
  | some l =>
    match decl env receiver with
    | .ok (.struct _) =>
      match l.fields[slot]? with
      | some (field, t) =>
        if field == name && sameTy depth t (expected receiver key) then some l else none
      | none => none
    | _ => none
  | none => none

/-- For either carrier kind, identify both the named signature entry and
the written field whose declared type resolves to that exact entry. -/
theorem check_sound {slot name receiver key}
    (h : check env owner slot name receiver key = some l) :
    recover env owner = some l ∧ (∃ fs, decl env receiver = .ok (.struct fs)) ∧
    l.fields[slot]? = some (name, expected receiver key) ∧
    l.types[slot]? = some (expected receiver key) ∧
    ∃ f, l.source[slot]? = some f ∧ f.name.text = name ∧
      typeOf env.declared depth f.ty = .ok (expected receiver key) := by
  unfold check at h
  split at h <;> try contradiction
  rename_i layout found
  split at h <;> try contradiction
  rename_i fs handler
  split at h <;> try contradiction
  rename_i field t atSlot
  split at h <;> try contradiction
  rename_i agrees
  have eq := Option.some.inj h
  subst l
  obtain ⟨sameName, sameType⟩ := Bool.and_eq_true_iff.mp agrees
  have entry : layout.fields[slot]? = some (name, expected receiver key) := by
    rw [atSlot, eq_of_beq sameName, type_exact _ _ _ sameType]
  refine ⟨found, ⟨fs, handler⟩, entry, ?_, ?_⟩
  · simp only [Layout.types, List.getElem?_map, entry, Option.map_some]
  · have fields := (recovered found).2.2.2.1
    unfold fieldTypes at fields
    rcases mapM_at fields slot with ⟨_, absent⟩ | ⟨f, p, pos, got, e⟩
    · rw [entry] at absent
      cases absent
    · rw [entry] at got
      cases got
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at e
      split at e <;> try contradiction
      rename_i resolved
      have pair := Prod.mk.inj (Except.ok.inj e)
      exact ⟨f, pos, pair.1, resolved.trans (congrArg Except.ok pair.2)⟩

end F0.V11.HitLayout
