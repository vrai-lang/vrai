import RustSearchChunks
import Lean.Elab.Deriving.ToExpr

/- An untrusted address per source successor, in evaluator order. Neither
   the IR edges nor an assumption about source/IR edge ordering is used. -/
namespace F0029.SourceIndex
open SourceSem

abbrev Table := List (List Val)
abbrev Addr := Nat × Nat

def lookup (t : Table) (a : Addr) : Option Val :=
  match t[a.1]? with
  | none => none
  | some block => block[a.2]?

def targets (t : Table) (ys : List Val) (js : List Addr) : Bool :=
  decide (js.map (lookup t) = ys.map some)

theorem targets_mem {t : Table} {ys : List Val} {js : List Addr}
    (h : targets t ys js = true) : ∀ y ∈ ys, y ∈ t.flatten := by
  unfold targets at h
  intro y hy
  have m : some y ∈ js.map (lookup t) := by
    rw [of_decide_eq_true h]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨a, _, found⟩ := List.mem_map.mp m
  unfold lookup at found
  split at found
  · cases found
  next block hb =>
    exact List.mem_flatten.mpr ⟨block, List.mem_of_getElem? hb, List.mem_of_getElem? found⟩

def checked (c : Ctx) (t : Table) : List Val → List (List Addr) → Bool
  | [], [] => true
  | x :: xs, js :: rest =>
      targets t (successors c x) js && decide (diagnose c x = .ok none) && checked c t xs rest
  | _, _ => false

theorem checked_sound {c : Ctx} {t : Table} {xs : List Val} {hs : List (List Addr)}
    (h : checked c t xs hs = true) :
    ∀ x ∈ xs, (∀ y ∈ successors c x, y ∈ t.flatten) ∧ diagnose c x = .ok none := by
  induction xs generalizing hs with
  | nil => simp
  | cons x xs ih =>
    cases hs with
    | nil => cases h
    | cons js rest =>
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨targets_mem h.1.1, h.1.2⟩
      · exact ih h.2 v hv

structure Plan where
  table : Table
  hints : List (List (List Addr))

def piece (g : Surface.Graph) (m : String) (p : Plan) (i : Nat) : Bool :=
  match load g m, p.table[i]?, p.hints[i]? with
  | .ready c _, some xs, some hs => checked c p.table xs hs
  | _, _, _ => false

variable {g : Surface.Graph} {m : String} {p : Plan} {k : Nat}

def suffix (g : Surface.Graph) (m : String) (p : Plan) (k : Nat) : Prop :=
  ∀ i, k ≤ i → i < p.table.length → piece g m p i = true

theorem cons (one : piece g m p k = true) (rest : suffix g m p (k + 1)) :
    suffix g m p k := by
  intro i le hi
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact one
  · exact rest i lt hi

theorem endSuffix (h : p.table.length = k) : suffix g m p k := by
  intro i le hi
  rw [h] at hi
  exact False.elim (Nat.not_lt_of_ge le hi)

/-- Recover the existing source verdict on the original, ordered rows. -/
theorem finish {rows : List Val} (exactRows : p.table.flatten = rows)
    (init : Chunks.startsIn g m rows = true) (all : suffix g m p 0) :
    checkSafe g m rows = true := by
  apply Chunks.finish init
  rw [← exactRows]
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨block, hb, hm⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  have ok := all i (Nat.zero_le i) lt
  unfold piece at ok
  cases e : load g m with
  | gap | stop => rw [e] at ok; cases ok
  | ready c starts =>
    cases hints : p.hints[i]? with
    | none => rw [e, hi, hints] at ok; cases ok
    | some hs =>
      rw [e, hi, hints] at ok
      simp only [Chunks.checkAt, e, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact checked_sound (c := c) (t := p.table) (xs := block) (hs := hs) ok x hm

-- Proposal generation is executable. A failed lookup deliberately
-- proposes an out-of-range block. No comparison function is trusted.
def arrange (xs : List Val) (width : Nat) : Table :=
  (List.range ((xs.length + width - 1) / width)).map fun i =>
    (xs.drop (i * width)).take width

def addresses (blocks : Table) (xs : List Val) (width : Nat)
    (edges : List (List (List Val))) : Plan :=
  let address := fun y =>
    let i := xs.findIdx (fun x => decide (x = y))
    if i < xs.length then (i / width, i % width) else (blocks.length, 0)
  ⟨blocks, edges.map fun block => block.map fun ys => ys.map address⟩

def timedPlan (c : Ctx) (xs : List Val) (width : Nat) : IO Plan := do
  let blocks := arrange xs width
  let start ← IO.monoNanosNow
  let edges := blocks.map fun block => block.map (successors c)
  let middle ← IO.monoNanosNow
  let p := addresses blocks xs width edges
  let stop ← IO.monoNanosNow
  -- Count the equality probes implied by each first-match index. The
  -- empty/missing case inspects the complete list.
  let hints := p.hints.flatten.flatten
  let n := xs.length
  let probes := hints.foldl (fun k a => k + min n (a.1 * width + a.2 + 1)) 0
  IO.println s!"SOURCE_PLAN {n} {hints.length} {probes} {middle - start} {stop - middle}"
  return p

deriving instance Lean.ToExpr for SourceSem.Val, SourceSem.Vals
deriving instance Lean.ToExpr for Plan

#print axioms targets_mem
#print axioms checked_sound
#print axioms finish
end F0029.SourceIndex
