import TraceInput

/-!
# Finite search over resolved observations (experimental)

A completed frontier contains exactly the clean chronological candidates.
A negative result is confined to these rows and this V11 program. It says
nothing about ordinary trace divergence or the correctness of a decoder.
-/

namespace F0.V11.TraceFrontier
open TraceInput
open SourceSem (Res)

set_option Elab.async false

/-- The caller resolves each observation. None flags an unsupported test,
even if an earlier row will empty the frontier. A hole is a supported test. -/
abbrev Reader := V → Res Bool
abbrev Row := List (Option Reader)

def resolvedTest (test : V → Bool) : Option Reader := some fun v => .ok (test v)

def readOne (test : Option Reader) (v : V) : Res Bool :=
  match test with
  | some f => f v
  | none => .fault

/-- The Boolean interpretation used by TraceInput.candidate. The search
separately requires successful evaluation, including after a false test. -/
def resolve (row : Row) : List (V → Bool) :=
  row.map fun test v => match readOne test v with
    | .ok b => b
    | _ => false

def framed (row : Row) : Bool := !row.isEmpty && row.all Option.isSome

-- Histories are newest first inside the frontier. The sole empty history
-- seeds initialization. No other history may restart or silently stutter.
def choices (p : Program) : List V → List V
  | [] => p.starts
  | v :: _ => legal.steps p v

def ready (p : Program) : List V → Bool
  | [] => true
  | v :: _ => match p.look v with
    | .ok (_, none) => true
    | _ => false

def expand (p : Program) (paths : List (List V)) : List (List V) :=
  paths.flatMap fun tr => (choices p tr).map fun v => v :: tr

/-- An evaluated false invariant or deadlock rules out a clean candidate.
Evaluation faults and gaps instead invalidate the entire layer. -/
def evaluated (p : Program) (row : Row) : List V → Bool
  | [] => false
  | v :: _ =>
    let known := match p.look v with
      | .ok (_, none) | .ok (_, some (.predicateFalse _)) | .ok (_, some .deadlock) => true
      | _ => false
    known && row.all fun test => match readOne test v with
      | .ok _ => true
      | _ => false

def keep (p : Program) (row : Row) : List V → Bool
  | [] => false
  | v :: _ => legal.good' p v && (resolve row).all (· v)

def retain (p : Program) (row : Row) (remaining : Nat) (layer : List (List V)) :
    Option (Nat × List (List V)) :=
  if layer.all (evaluated p row) then some (remaining, layer.filter (keep p row))
  else none

def advance (p : Program) (row : Row) (paths : List (List V)) (remaining cost : Nat) :
    Option (Nat × List (List V)) :=
  if cost ≤ remaining then retain p row (remaining - cost) (expand p paths)
  else none

/-- Recurse on reversed rows to consume them in chronological order.
Charge one unit per proposed state, including starts, duplicates and misses.
Check capacity before constructing the layer. No visited-state pruning. -/
def sweep (p : Program) (limit : Nat) : List Row → Option (Nat × List (List V))
  | [] => some (limit, [[]])
  | row :: earlier =>
    match sweep p limit earlier with
    | none => none
    | some (remaining, paths) =>
      if paths.all (ready p) then
        advance p row paths remaining (paths.map fun tr => (choices p tr).length).sum
      else none

/-- Both inputs and output histories here are chronological. Absence means
the search was inconclusive, whereas some [] is a completed exclusion. -/
def frontier (p : Program) (limit : Nat) : List Row → Option (List (List V))
  | [] => none
  | r :: rs =>
    if !p.starts.isEmpty && (r :: rs).all framed then
      match sweep p limit (r :: rs).reverse with
      | none => none
      | some (_, paths) => some (paths.map List.reverse)
    else none

inductive Answer where
  | found (states : List V)
  | noMatch
  | inconclusive
  deriving DecidableEq

def search (p : Program) (limit : Nat) (rows : List Row) : Answer :=
  match frontier p limit rows with
  | none => .inconclusive
  | some [] => .noMatch
  | some (states :: _) => .found states

theorem aligned_last {α β : Type} (test : α → β → Bool)
    (xs : List α) (ys : List β) (x : α) (y : β) :
    aligned test (xs ++ [x]) (ys ++ [y]) = true ↔
      aligned test xs ys = true ∧ test x y = true := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq, List.length_append]
  constructor
  · rintro ⟨len, ok⟩
    have eq := Nat.add_right_cancel (show xs.length + 1 = ys.length + 1 from len)
    rw [List.zip_append eq, List.all_append, Bool.and_eq_true] at ok
    exact ⟨⟨eq, ok.1⟩, by simpa using ok.2⟩
  · rintro ⟨⟨eq, ok⟩, last⟩
    refine ⟨by simp [eq], ?_⟩
    rw [List.zip_append eq, List.all_append, Bool.and_eq_true]
    exact ⟨ok, by simpa using last⟩

def live (p : Program) (tr : List V) := tr.isEmpty || legal p tr

def Valid (p : Program) (rows : List Row) (tr : List V) : Prop :=
  live p tr = true ∧ aligned (fun (r : List (V → Bool)) v => r.all (· v))
    (rows.reverse.map resolve) tr.reverse = true

theorem live_cons (p : Program) (v : V) (tr : List V) :
    live p (v :: tr) = true ↔
      live p tr = true ∧ v ∈ choices p tr ∧ legal.good' p v = true := by
  cases tr with
  | nil => simp [live, legal, choices, mem_iff]
  | cons u us =>
    change (legal p (u :: us) && legal.good' p v && mem v (legal.steps p u)) = true ↔
      legal p (u :: us) = true ∧ v ∈ legal.steps p u ∧ legal.good' p v = true
    simp only [Bool.and_eq_true, mem_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem valid_cons (p : Program) (r : Row) (rs : List Row) (v : V) (tr : List V) :
    Valid p (r :: rs) (v :: tr) ↔
      (Valid p rs tr ∧ v ∈ choices p tr) ∧ keep p r (v :: tr) = true := by
  unfold Valid
  rw [live_cons, List.reverse_cons, List.reverse_cons, List.map_append,
      List.map_singleton, aligned_last, keep, Bool.and_eq_true]
  exact ⟨fun ⟨⟨a, b, c⟩, d, e⟩ => ⟨⟨⟨a, d⟩, b⟩, c, e⟩,
         fun ⟨⟨⟨a, d⟩, b⟩, c, e⟩ => ⟨⟨a, b, c⟩, d, e⟩⟩

theorem expand_mem (p : Program) (paths : List (List V)) (v : V) (tr : List V) :
    v :: tr ∈ expand p paths ↔ tr ∈ paths ∧ v ∈ choices p tr := by
  unfold expand
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨prev, hp, h⟩
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hp, hw⟩
  · rintro ⟨hp, hv⟩
    exact ⟨tr, hp, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

/-- Both directions of the induction include the initialization seed.
Every completed layer extends exactly the surviving predecessor chains. -/
theorem sweep_exact {p limit rows remaining paths}
    (h : sweep p limit rows = some (remaining, paths)) :
    ∀ tr : List V, tr ∈ paths ↔ Valid p rows tr := by
  induction rows generalizing remaining paths with
  | nil =>
    rw [sweep] at h
    cases h
    intro tr
    cases tr <;> simp [Valid, live, aligned]
  | cons r rs ih =>
    rw [sweep] at h
    split at h <;> try contradiction
    rename_i k prev earlier
    split at h <;> try contradiction
    unfold advance at h
    split at h <;> try contradiction
    unfold retain at h
    split at h <;> try contradiction
    cases h
    intro tr
    cases tr with
    | nil => simp [Valid, aligned, keep]
    | cons v vs =>
      rw [List.mem_filter, expand_mem, ih earlier, valid_cons]

theorem valid_chrono (p : Program) (r : Row) (rs : List Row) (states : List V) :
    Valid p (r :: rs).reverse states.reverse ↔
      candidate p ((r :: rs).map resolve) states = true := by
  unfold Valid live candidate
  rw [List.reverse_reverse, List.reverse_reverse, List.isEmpty_reverse, Bool.and_eq_true]
  cases states with
  | nil => simp [aligned]
  | cons v vs => simp

/-- Membership in a completed frontier is equivalent to the original
candidate checker on the full chronological path, in either direction. -/
theorem frontier_exact {p limit rows paths} (h : frontier p limit rows = some paths)
    (states : List V) :
    states ∈ paths ↔ candidate p (rows.map resolve) states = true := by
  cases rows with
  | nil => cases h
  | cons r rs =>
    rw [frontier] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i remaining revs doneRows
    cases h
    rw [List.mem_map, ← valid_chrono, ← sweep_exact doneRows]
    constructor
    · rintro ⟨tr, mem, rfl⟩
      rwa [List.reverse_reverse]
    · exact fun mem => ⟨states.reverse, mem, List.reverse_reverse _⟩

theorem found_sound {p limit rows states} (h : search p limit rows = .found states) :
    candidate p (rows.map resolve) states = true := by
  unfold search at h
  split at h <;> try contradiction
  rename_i first rest doneRows
  cases h
  exact (frontier_exact doneRows _).mp List.mem_cons_self

theorem noMatch_iff {p limit rows paths} (doneRows : frontier p limit rows = some paths) :
    search p limit rows = .noMatch ↔
      ¬ ∃ states, candidate p (rows.map resolve) states = true := by
  rw [search, doneRows]
  cases paths with
  | nil =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rintro ⟨states, ok⟩
    exact List.not_mem_nil ((frontier_exact doneRows states).mpr ok)
  | cons first rest =>
    constructor
    · intro h
      cases h
    · intro absent
      exact False.elim (absent ⟨first, (frontier_exact doneRows first).mp List.mem_cons_self⟩)

theorem noMatch_sound {p limit rows} (h : search p limit rows = .noMatch) :
    ¬ ∃ states, candidate p (rows.map resolve) states = true := by
  cases doneRows : frontier p limit rows with
  | none => simp [search, doneRows] at h
  | some paths => exact (noMatch_iff doneRows).mp h

theorem found_iff {p limit rows paths} (doneRows : frontier p limit rows = some paths) :
    (∃ states, search p limit rows = .found states) ↔
      ∃ states, candidate p (rows.map resolve) states = true := by
  constructor
  · rintro ⟨states, found⟩
    exact ⟨states, found_sound found⟩
  · rintro ⟨states, ok⟩
    have mem := (frontier_exact doneRows states).mpr ok
    rw [search, doneRows]
    cases paths with
    | nil => cases mem
    | cons first rest => exact ⟨first, rfl⟩

end F0.V11.TraceFrontier
