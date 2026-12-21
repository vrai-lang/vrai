import RustSearchQuote

/- A duplicate cannot map back to two different positions. No correctness
   or injectivity assumption about the proposed function is required. -/
namespace F0029.Positions

variable {α : Type}

def scan (find : α → Option Nat) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, i => decide (find x = some i) && scan find xs (i + 1)

private theorem scanned {find : α → Option Nat} {xs : List α} {i : Nat}
    (h : scan find xs i = true) :
    xs.Nodup ∧ ∀ x ∈ xs, ∃ j, i ≤ j ∧ find x = some j := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨tail, loc⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, tail⟩, ?_⟩
    · intro mem
      obtain ⟨j, hj, eq⟩ := loc x mem
      exact Nat.ne_of_lt hj (Option.some.inj (h.1.symm.trans eq))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨i, Nat.le_refl _, h.1⟩
      obtain ⟨j, hj, eq⟩ := loc y mem
      exact ⟨j, Nat.le_of_lt hj, eq⟩

theorem nodup (find : α → Option Nat) {xs : List α} (h : scan find xs 0 = true) :
    xs.Nodup := (scanned h).1

open SpockIR Pipeline

-- The order ignores nominal type IDs. Resolve ties by structural equality.
abbrev Bucket := List (Val × Nat)
abbrev Index := Tree (Val × Bucket)

private def inBucket (x : Val) : Bucket → Option Nat
  | [] => none
  | (y, i) :: ys => if Val.eqB x y then some i else inBucket x ys

def lookup (t : Index) (x : Val) : Option Nat :=
  match Tree.lookup Val.cmp x t with
  | none => none
  | some ys => inBucket x ys

/-- Only the planner constructs the index. Its entries are untrusted hints. -/
def plan (xs : List Val) : Index := Id.run do
  let mut t : Std.TreeMap Val Bucket compare := {}
  for (x, i) in xs.zipIdx do
    let bucket := (t.get? x).getD []
    t := t.insert x ((x, i) :: bucket)
  return Tree.ofList t.toList

-- Nonadjacent repeats, a substituted position, and two distinct nominal
-- values in the very same comparison bucket.
private def a := Val.atom 3 0
private def b := Val.atom 4 0
private def collision : Index := .node .leaf (a, [(a, 0), (b, 1)]) .leaf

example : scan (lookup collision) [a, b] 0 = true := by decide +kernel
example : scan (lookup collision) [a, b, a] 0 = false := by decide +kernel
example : scan (lookup collision) [b, a] 0 = false := by decide +kernel
example : scan (lookup .leaf) [a] 0 = false := by decide +kernel
#guard scan (lookup (plan [a, b])) [a, b] 0
#guard !scan (lookup (plan [a, b, a])) [a, b, a] 0

#print axioms nodup
end F0029.Positions
