import V11TemporalCert
import Std.Data.TreeMap
import Std.Data.HashSet

/-! Runtime subset of the untrusted V11TemporalSearch proposal routines.
Keep the original edge order and balanced splits. No quotation, file reader
or verdict. A missing result never supplies a prefix as complete evidence. -/
namespace F0.V11.NativeSearch

def treeOf {α} (xs : List (V × α)) : Option (Map α) :=
  go (xs.length + 1) xs
where
  go : Nat → List (V × α) → Option (Map α)
    | _, [] => some .leaf
    | 0, _ => none
    | fuel + 1, ys => do
      let mid := ys.length / 2
      let (v, a) :: rest := ys.drop mid | none
      return .node (← go fuel (ys.take mid)) v a (← go fuel rest)

abbrev Piece := List Nat × (Nat → Empty)

def join (parts : List Piece) : Option Piece :=
  go (parts.length + 1) parts
where
  go : Nat → List Piece → Option Piece
    | _, [] => some ([], fun _ => .done)
    | _, [p] => some p
    | 0, _ => none
    | fuel + 1, ps => do
      let n := ps.length / 2
      let (a, low) ← go fuel (ps.take n)
      let (b, high) ← go fuel (ps.drop n)
      return (a ++ b, fun k => .split (k + a.length) (low k) (high (k + a.length)))

abbrev Next := Std.HashMap Nat (List Nat)

def nextOf (arcs : List Arc) (src dst : Arc → Nat) : Next :=
  arcs.foldl (fun m a => m.insert (src a) (dst a :: m.getD (src a) [])) ∅

-- Each edge discovers at most one new vertex. Only the supplied starts
-- can be repeated.
def route (arcs : List Arc) (from_ : List Nat) (goal : Nat → Bool) : Option (List Nat) := do
  let next := nextOf arcs (·.src) (·.dst)
  let mut seen : Std.HashMap Nat (Option Nat) := from_.foldl (fun m v => m.insert v none) ∅
  let mut queue := from_.toArray
  for i in [:from_.length + arcs.length] do
    let v ← queue[i]?
    if goal v then
      let mut path := [v]
      let mut cur := v
      for _ in [:seen.size] do
        let some w := (seen.get? cur).join | return path
        path := w :: path
        cur := w
      none
    for w in next.getD v [] do
      if !seen.contains w then
        seen := seen.insert w (some v)
        queue := queue.push w
  none

/-- A closed walk from `h` through a fair component that meets every condition, without its last node. -/
def tour (cs : List Cond) (arcs : List Arc) (h : Nat) : Option (List Nat) := do
  let wants := cs.filterMap fun
    | .often c => arcs.find? (·.has c)
    | .strong _ t => arcs.find? (·.has t)
  let wants := if wants.isEmpty then (arcs.find? (·.src == h)).toList else wants
  let (at_, walk) ← wants.foldlM (fun (at_, walk) a => do
    pure (a.dst, walk ++ (← route arcs [at_] (· == a.src)))) (h, [])
  pure (walk ++ (← route arcs [at_] (· == h)).dropLast)

end F0.V11.NativeSearch
