import SourceStatementV11

/-!
# A claim for every size of one type

Unsigned and experimental. `SourceStatementV11.Claim` is about one graph, and so about the one list of atoms
that a model gives to an abstract type. `FamilyClaim g m T` says the same of every graph that differs from
`g` only in the atoms that model `m` gives to `T`: any positive number of them, under any names that
are free in the source. The number is a variable of the statement, and nothing in it is bounded.

It is a claim beside `Claim` and no change to it. The reader is the same `readC`. So a family claim gives `Claim` itself for every
number of atoms (`at_size`), also on the source as it was written (`at_source`). It says one thing more, whether deadlock
is checked. `Claim` leaves that to the source.

That a model loads at every size is part of what is claimed, and no premise. `exists_fresh` shows that every size has a graph.
-/

namespace FamilyStatementV11
open Surface F0.V11 SourceStatementV11
open F0.Loading (Pending)
open SourceDraft (Setting Scope)

/-! ## The graphs of a family -/

def resize (T : String) (ls : List Ident) : ModelEntry → ModelEntry
  | .atoms t old s => .atoms t (if t.text == T then ls else old) s
  | e => e

/-- Count files before looking for a binding. Even an empty second entry is ambiguous. -/
private def uniqueEntry (g : Graph) : Bool :=
  (g.files.filter (·.path == g.entry)).length == 1

/-- Change only the entry model. An imported model with the same name is independent. -/
def withAtoms (g : Graph) (m T : String) (ls : List Ident) : Graph :=
  { g with files := g.files.map fun f =>
    if uniqueEntry g && f.path == g.entry then
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.map (resize T ls) } else x)
      | x => x } } else f }

/-- Only direct bindings in the unique entry file count. Keep duplicates for `varies` to reject. -/
def domains (g : Graph) (m T : String) : List (List Ident) :=
  (g.files.filter fun f => uniqueEntry g && f.path == g.entry).flatMap fun f =>
    f.ast.items.flatMap fun
    | .model x => if x.name.text == m then
        x.entries.filterMap fun
          | .atoms t xs _ => if t.text == T then some xs else none
          | _ => none
      else []
    | _ => []

/-- The single-file reader can accept declarations outside the module grammar. -/
private def localNames (items : List Item) : List String :=
  items.flatMap fun
    | .const c => [c.name.text]
    | .struct s => [s.name.text]
    | .fn f => [f.name.text]
    | .type t => t.name.text :: match t.def_ with
      | .variant cs => cs.map (·.name.text)
      | _ => []
    | .spec s => [s.name.text]
    | .model m => [m.name.text]
    | _ => []

/-- The keys and aliases checked by `Link.apart` at the entry, plus the atoms of other types.
Compute the scope on the original files, without resolving a model or testing whether a
renaming loads. An unopened declaration in an import does not reserve its local spelling. -/
def taken (g : Graph) (T : String) : List String :=
  let items := ((g.files.find? (·.path == g.entry)).map (·.ast.items)).getD []
  let keys := match (Link.scopes g true).toOption.bind (·.getLast?) with
    | some root => root.visible.map (·.key) ++ root.imports.filterMap (·.alias)
    | none => localNames items
  keys ++ items.flatMap fun
    | .model x => x.entries.flatMap fun
      | .atoms t xs _ => if t.text == T then [] else xs.map (·.text)
      | _ => []
    | _ => []

/-- The names are distinct, and free in the source. -/
def fresh (g : Graph) (T : String) (ls : List Ident) : Bool :=
  let reserved := taken g T
  distinct (ls.map (·.text)) &&
    ls.all fun x => !reserved.contains x.text && !builtinNames.contains x.text

/-! ## The claim -/

/-- The model loads, it checks deadlock or not as stated, and no reachable state fails or has a gap. -/
def SafeWith (g : Graph) (m : String) (scope : F0.Canonical.Coverage) (deadlock : Bool) : Prop :=
  ∃ c, (readC g m = .ok c ∧ c.base.scope = scope) ∧ c.base.deadlock = deadlock ∧ c.Safe

/-- `Claim` for safety, and whether deadlock is checked. -/
def ClaimWith (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) (deadlock : Bool) : Prop :=
  ∃ plan filters, Describes g m scope constraints pending plan filters ∧
    SafeWith g m (coverageOf plan) deadlock

/-- Model `m` is safe for every positive number of elements of `T`. The source gives `T` its atoms
exactly once, and the source as written is one of the graphs. -/
structure FamilyClaim (g : Graph) (m T : String) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) (deadlock : Bool) : Prop where
  varies : ∃ old, domains g m T = [old] ∧ old ≠ [] ∧ fresh g T old = true
  every : ∀ N, 0 < N → ∀ ls : List Ident, ls.length = N → fresh g T ls = true →
    ClaimWith (withAtoms g m T ls) m scope constraints pending deadlock

/-! ## What it gives for one size -/

theorem claim_of {g m scope ks pending dl} (h : ClaimWith g m scope ks pending dl) :
    Claim g m scope ks pending .safe := by
  obtain ⟨plan, fs, d, c, ⟨r, s⟩, _, safe⟩ := h
  exact ⟨plan, fs, d, c, ⟨r, s⟩, safe⟩

/-- For any number of atoms, today's claim. -/
theorem at_size {g m T scope ks pending dl} (h : FamilyClaim g m T scope ks pending dl)
    (ls : List Ident) (some : ls ≠ []) (free : fresh g T ls = true) :
    Claim (withAtoms g m T ls) m scope ks pending .safe :=
  claim_of (h.every _ (List.length_pos_iff.mpr some) ls rfl free)

private theorem map_id' {α} {f : α → α} : ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (by simp), map_id' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- With its own atoms a graph is itself. -/
theorem withAtoms_self {g m T old} (h : domains g m T = [old]) : withAtoms g m T old = g := by
  have mine : ∀ xs ∈ domains g m T, xs = old := by rw [h]; simp
  unfold withAtoms
  congr 1
  refine map_id' fun f hf => ?_
  split <;> try rfl
  rename_i selected
  congr 1
  have : f.ast.items.map _ = f.ast.items := map_id' (f := fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.map (resize T old) } else x)
      | x => x) fun i hi => ?_
  · rw [this]
  cases i <;> try rfl
  rename_i x
  dsimp only
  congr 1
  split
  · rename_i named
    congr 1
    refine map_id' fun e he => ?_
    cases e <;> try rfl
    rename_i t xs s
    dsimp only [resize]
    by_cases eq : (t.text == T) = true
    · rw [ite_eq_left eq]
      congr 1
      refine (mine xs ?_).symm
      refine List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, selected⟩,
        List.mem_flatMap.mpr ⟨_, hi, ?_⟩⟩
      dsimp only
      rw [ite_eq_left named]
      exact List.mem_filterMap.mpr ⟨_, he, by simp only [eq, ite_true]⟩
    · rw [ite_eq_right eq]
  · rfl

/-- And so today's claim about the source as it is written. -/
theorem at_source {g m T scope ks pending dl old} (h : FamilyClaim g m T scope ks pending dl)
    (is : domains g m T = [old]) : Claim g m scope ks pending .safe := by
  obtain ⟨old', d, some, free⟩ := h.varies
  cases List.cons.inj (d.symm.trans is) |>.1
  exact withAtoms_self is ▸ at_size h old some free

/-! ## No size is left out -/

private def longest (xs : List String) : Nat := xs.foldr (fun x n => max x.length n) 0

private theorem le_longest {x : String} : ∀ {xs : List String}, x ∈ xs → x.length ≤ longest xs
  | y :: ys, h => by
    simp only [longest, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_longest h) (Nat.le_max_right _ _)

private def mark (n : Nat) : Ident := ⟨String.ofList (List.replicate n 'x'), default⟩

private theorem mark_length (n : Nat) : (mark n).text.length = n := by simp [mark]

private theorem distinct_marks (k : Nat) : ∀ n, distinct (((List.range' k n).map mark).map (·.text)) = true
  | 0 => rfl
  | n + 1 => by
    simp only [List.range'_succ, List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, distinct_marks (k + 1) n⟩
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    intro h
    simp only [List.map_map, List.mem_map, List.mem_range'_1, Function.comp] at h
    obtain ⟨j, hj, e⟩ := h
    have := congrArg String.length e
    rw [mark_length, mark_length] at this
    omega

/-- Every size has names for its atoms, whatever the source declares. -/
theorem exists_fresh (g : Graph) (T : String) (N : Nat) :
    ∃ ls : List Ident, ls.length = N ∧ fresh g T ls = true := by
  refine ⟨(List.range' (longest (taken g T ++ builtinNames) + 1) N).map mark, by simp, ?_⟩
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨distinct_marks _ _, fun x hx => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have long : ∀ y ∈ taken g T ++ builtinNames, y ≠ (mark n).text := fun y hy e => by
    have := le_longest hy
    rw [e, mark_length] at this
    have := (List.mem_range'_1.mp hn).1
    omega
  constructor <;> (rw [← Bool.not_eq_true, List.contains_iff_mem]; intro h)
  · exact long _ (List.mem_append_left _ h) rfl
  · exact long _ (List.mem_append_right _ h) rfl

end FamilyStatementV11
