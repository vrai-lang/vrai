import QRead

/-! Untrusted search. Try a fair clause at a time, in turn, from each start.
No assumption that this schedule is fair or even legal is used by the proof.
A repeated state only proposes a loop. Check the entire behavior, including
stuttering, action fairness, and falsity of the source formula, before use. -/
namespace F0.V11.QInd

def advance (f : Fairness) (v : V) : List Clause → Option (V × List Clause)
  | [] => some (v, [])
  | k :: ks => do
    match f.changes k v with
    | .ok (w :: _) => some (w, ks ++ [k])
    | .ok [] =>
      let (w, rest) ← advance f v ks
      return (w, k :: rest)
    | _ => none

def walk (f : Fairness) : Nat → List Clause → List V → V → Option (Loop V) × Nat
  | 0, _, _, _ => (none, 0)
  | n+1, queue, stem, v =>
    match advance f v queue with
    | none => (none, n)
    | some (w, rest) =>
      let path := stem ++ [v]
      if mem w path then
        (Loop.of path (.back (path.findIdx (fun u => w.same u))), n)
      else walk f n rest path w

/-- The two-state sweep's state budget is shared across all starts and all
properties. Only completed loops are retained. Exhaustion proves nothing. -/
def traces (p : Program) (f : Fairness) (limit : Nat) : List (Loop V) := Id.run do
  let mut left := limit
  let mut found := []
  for v in p.starts do
    if left == 0 then break
    let (loop, budgetLeft) := walk f left f.clauses [] v
    left := budgetLeft
    if let some l := loop then found := l :: found
  return found.reverse

end F0.V11.QInd
