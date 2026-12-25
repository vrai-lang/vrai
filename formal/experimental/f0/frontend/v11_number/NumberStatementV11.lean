import SourceStatementV11

/-!
# A claim for every value of one constant

Unsigned and experimental. `SourceStatementV11.Claim` is about one graph, and so about the one value that a model gives to
a constant. `NumberClaim g m x lo hi` says the same of every graph that differs from `g` only in the number that model `m`
gets for the constant `x`: each integer from `lo` to `hi`. The constant and its domain are parts of the claim. The source does not
state them, and its own value is one of the numbers or not.

It is a claim beside `Claim` and no change to it: for each number it gives `Claim` itself, with today's reader and its limits.
At the number that the source has, that is `Claim` for the source as it is written (`at_source`).

- A model may get the constant from a model that it extends. The number is then written there, where the source has it. Other models
  that extend that one change with it, and the claim is not about them.
- Numbers below zero are left out. The parser reads `-1` as an operator on `1`, so no source has a graph with such a literal.
- `FamilyStatementV11.FamilyClaim` is the same for the atoms of a type. The two differ in what they write into the graph and in the
  reader, which for atoms needs a higher limit than today's. One statement could have the change to the graph as a parameter.
-/

namespace NumberStatementV11
open Surface F0.V11 SourceStatementV11
open F0.Loading (Pending)
open SourceDraft (Setting Scope)

/-! ## The graphs -/

def models (g : Graph) (o : String) : List ModelItem :=
  g.files.flatMap fun f => f.ast.items.filterMap fun
    | .model y => if y.name.text == o then some y else none
    | _ => none

/-- What the entries of model `o` itself give to `x`. -/
def values (g : Graph) (o x : String) : List Expr :=
  (models g o).flatMap fun y => y.entries.filterMap fun
    | .const c v _ => if c.text == x then some v else none
    | _ => none

/-- The model that gives `x` its value in `m`: `m` itself, or the nearest one that it extends. There is none if two files have a
model of that name, since the number could then be the one of the other. -/
def owner (g : Graph) (x : String) : Nat → String → Option String
  | 0, _ => none
  | n + 1, m => match models g m with
    | [y] => if !(values g m x).isEmpty then some m else y.base.bind fun b => owner g x n b.text
    | _ => none

def ownerOf (g : Graph) (m x : String) : Option String := owner g x (g.models.length + 1) m

def literal (n : Int) : Expr → Expr
  | .mk _ s => .mk (.int n) s

def setNumber (x : String) (n : Int) : ModelEntry → ModelEntry
  | .const c v s => .const c (if c.text == x then literal n v else v) s
  | e => e

/-- The graph in which model `o` gives the number `n` to `x`. Nothing else changes. -/
def withNumber (g : Graph) (o x : String) (n : Int) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model y => .model (if y.name.text == o then
          { y with entries := y.entries.map (setNumber x n) } else y)
      | i => i } } }

/-! ## The claim -/

/-- For each number from `lo` to `hi`, model `m` has the outcome `out n`. The source gives `x` its value once, in model `o`. -/
structure NumberClaim (g : Graph) (m o x : String) (lo hi : Int) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) (out : Int → Outcome) : Prop where
  natural : 0 ≤ lo
  inhabited : lo ≤ hi
  owned : ownerOf g m x = some o
  once : ∃ v, values g o x = [v]
  every : ∀ n, lo ≤ n → n ≤ hi → Claim (withNumber g o x n) m scope constraints pending (out n)

/-! ## What it gives for the source -/

private theorem map_id' {α} {f : α → α} : ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (by simp), map_id' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- With its own number a graph is itself. -/
theorem withNumber_self {g o x n s} (h : values g o x = [.mk (.int n) s]) : withNumber g o x n = g := by
  have mine : ∀ v ∈ values g o x, v = .mk (.int n) s := by rw [h]; simp
  unfold withNumber
  congr 1
  refine map_id' fun f hf => ?_
  congr 1
  have : f.ast.items.map _ = f.ast.items := map_id' (f := fun
      | .model y => .model (if y.name.text == o then
          { y with entries := y.entries.map (setNumber x n) } else y)
      | i => i) fun i hi => ?_
  · rw [this]
  cases i <;> try rfl
  rename_i y
  dsimp only
  congr 1
  split
  · rename_i named
    congr 1
    refine map_id' fun e he => ?_
    cases e <;> try rfl
    rename_i c v t
    dsimp only [setNumber]
    split
    · rename_i eq
      congr 1
      have : v = .mk (.int n) s := by
        refine mine v (List.mem_flatMap.mpr ⟨y, ?_, List.mem_filterMap.mpr ⟨_, he, by simp only [eq, ite_true]⟩⟩)
        exact List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨_, hi, by simp only [named, ite_true]⟩⟩
      rw [this]; rfl
    · rfl
  · rfl

/-- Today's claim about the source as it is written, if its own number is in the domain. -/
theorem at_source {g m o x lo hi scope ks pending out n s} (h : NumberClaim g m o x lo hi scope ks pending out)
    (is : values g o x = [.mk (.int n) s]) (low : lo ≤ n) (high : n ≤ hi) : Claim g m scope ks pending (out n) := by
  have := h.every n low high
  rwa [withNumber_self is] at this

/-- No domain is safe and has a failure. -/
theorem exclusive {g m o x lo hi lo' hi' scope scope' ks ks' pending pending' f n} {tr : Int → List V}
    (a : NumberClaim g m o x lo hi scope ks pending fun _ => .safe)
    (b : NumberClaim g m o x lo' hi' scope' ks' pending' fun n => .violation (tr n) f)
    (low : lo ≤ n) (high : n ≤ hi) (low' : lo' ≤ n) (high' : n ≤ hi') : False :=
  claim_exclusive (a.every n low high) (b.every n low' high')

end NumberStatementV11
