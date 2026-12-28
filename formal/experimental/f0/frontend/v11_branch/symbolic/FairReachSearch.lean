import FairReachCert
import V11TemporalQuote

/-! Untrusted search. Only the current path is kept. Try closing a loop at any earlier
position, including a stutter at the end. Never interpret running out of fuel as a
refutation. The kernel checks both the reader output and the proposed evidence. -/

namespace F0.V11.Search.FairReach
open F0.V11.FairReach Lean Elab Term

deriving instance ToExpr for Question
deriving instance ToExpr for Evidence

def goal (q : Question) (v : V) : Bool :=
  match q.test v with
  | .ok true => true
  | _ => false

def close (q : Question) (start : V) (path : List V) (n : Nat) : Option (Loop V × Nat) :=
  (List.range path.length).reverse.findSome? fun i => do
    let l ← Loop.of path (.back i)
    guard (witness q start l n)
    return (l, n)

/-- Keep the prefix simple. Only the first hit is subject to the horizon.
After it, a fair loop can need several visits to the same state. -/
def visit (q : Question) (start : V) (visits : Nat) : Nat → V → List V → Option Nat →
    StateM Nat (Option (Loop V × Nat))
  | 0, _, _, _ => pure none
  | fuel + 1, v, before, hit => do
    if (← get) == 0 then return none
    modify (· - 1)
    let path := before ++ [v]
    let hit := if hit.isNone && goal q v then some before.length else hit
    if let some n := hit then
      if let some l := close q start path n then return some l
    else if q.bound.any (· ≤ before.length) then return none
    let next := q.program.edges v
    let candidates := if hit.isSome then next else next.filter (goal q) ++ next.filter (!goal q ·)
    let suffix := path.drop (hit.getD 0)
    for w in candidates do
      if mem w suffix then
        if hit.isNone || visits == 1 || v.same w then continue
        if suffix.countP (w.same ·) ≥ visits then continue
      if let some l ← visit q start visits fuel w path hit then return some l
    return none

/-- Preserve the simple-path search first. Different fairness clauses may require
different trips through a junction. Try up to one visit per clause with the
remaining work allowance. Only `witness` can accept a loop. -/
def fromStart (q : Question) (start : V) : StateM Nat (Option (Loop V × Nat)) := do
  let simple ← visit q start 1 Sym.deep start [] none
  let clauses := q.fair.clauses.length
  if simple.isSome || clauses ≤ 1 then return simple
  visit q start clauses Sym.deep start [] none

def propose (q : Question) : Option Evidence := do
  let some v := q.program.starts.head? | none
  let f := BranchInduct.pattern v
  guard (BranchInduct.covers q.program f)
  guard (BranchInduct.check q.program.prog (localCheck q false f.term) Sym.deep ⟨f.cube, []⟩)
  if accepts q .traps then return .traps
  let paths ← q.program.starts.mapM fun s => (fromStart q s).run' Sym.deep
  guard (accepts q (.paths paths))
  return .paths paths

def fromFile (file model : String) : TermElabM Question := do
  let some q := readQuestion (← graphFile file) model | throwError "unsupported fair reachability request"
  return q

elab "question% " path:str model:str : term => do
  return toExpr (← fromFile path.getString model.getString)

elab "proposal% " path:str model:str : term => do
  let some e := propose (← fromFile path.getString model.getString) | throwError "no checked proposal"
  return toExpr e

end F0.V11.Search.FairReach
