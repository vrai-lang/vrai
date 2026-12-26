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

/-- Search simple prefixes before and after a hit. A hit may need an unbounded suffix
even at horizon zero. The work allowance only limits proposals. -/
def visit (q : Question) (start : V) : Nat → V → List V → Option Nat →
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
    for w in candidates do
      if mem w (path.drop (hit.getD 0)) then continue
      if let some l ← visit q start fuel w path hit then return some l
    return none

def propose (q : Question) : Option Evidence := do
  let some v := q.program.starts.head? | none
  let f := BranchInduct.pattern v
  guard (BranchInduct.covers q.program f)
  guard (BranchInduct.check q.program.prog (localCheck q false f.term) Sym.deep ⟨f.cube, []⟩)
  if accepts q .traps then return .traps
  let paths ← q.program.starts.mapM fun s => (visit q s Sym.deep s [] none).run' Sym.deep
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
