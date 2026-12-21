import ScalarData
import ScalarAdmission
import Raw

namespace B1.V1.Tests
open Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 100

-- Before the cut this graph passed broad lexical recognition. Raw.Reads
-- requires a nonnegative child under .neg, even though both values fit.
example : (scope malformed (strict "probe")).isSome = true := by decide +kernel
example : (classify malformed (strict "probe")).isSome = false := by decide +kernel
example (Γ w p s t i) :
    ¬ F0029.Raw.Reads Γ w (.mk (.unary .neg (.mk (.int (-5)) p)) s) t i := by
  intro h
  cases h with
  | neg _ nonneg _ => exact (by decide : ¬ (0 : Int) ≤ -5) nonneg

def die := sourceGraph% "die_hard"
example : Eligible die (strict "die_hard") := eligible_iff.mp (by decide +kernel)

def checkCase (id : String) (expected : Bool) : IO Unit := do
  let g ← load id
  let [m] := g.models | throw (IO.userError id)
  let c := strict m
  let got := classify g c
  unless got.isSome == expected do
    throw (IO.userError s!"{id}: expected {expected}, got {repr (got.map Candidate.cost)}")
  if let some q := got then
    if ["die_hard","split","pastPoint","high"].contains id then
      IO.println s!"{id}: {repr q.cost}"

#eval do
  for id in ["die_hard","minimum","maximum","zero","minus","plus","not","flat","shadow",
      "require","singleton","split","point","pastPoint","high","call","eq","ne","lt"] do
    checkCase id true
  for id in ["doubleNeg","neg","above","below","nested","conditionalLet","crossSort",
      "negative","reversed","exclusive","over","forbiddenUnused","mul","div","rem",
      "gt","le","ge","and","or"] do
    checkCase id false
  for id in ["neg","doubleNeg","conditionalLet","nested","negative","mul","div","rem",
      "gt","le","ge","forbiddenUnused"] do
    unless (scope (← load id) (strict "probe")).isSome do
      throw (IO.userError s!"{id}: expected broad recognition before the v1 restriction")
  let some over := read (← load "over") (strict "probe") | throw (IO.userError "bad range probe")
  unless over.cost.ranges == 4097 && within {over.cost with ranges := 4096} do
    throw (IO.userError "split ranges must fail on aggregate width alone")
  for (id,n) in [("atNodes",65536),("overNodes",65537)] do
    let g ← load id
    let c := strict "probe"
    let some q := read g c | throw (IO.userError s!"bad repeated call graph {id}")
    unless q.cost.nodes == n && within {q.cost with nodes := 65536} &&
        (classify g c).isSome == decide (n ≤ 65536) do
      throw (IO.userError s!"{id} cost {repr q.cost}")

def nestedNot : Nat → Expr
  | 0 => .mk (.bool true) default
  | n+1 => .mk (.unary .not (nestedNot n)) default

def lexicalEdge (n : Nat) :=
  (Lex.resolve 127 ⟨"T",[],[],[],false⟩ false (nestedNot n)).isSome

example : lexicalEdge 126 = true ∧ lexicalEdge 127 = false := by decide +kernel

-- Independent charge edges, including syntactically distinct measures
-- that the narrower lexical traversal may reject sooner.
example : within limits = true := by decide +kernel
example : [
    {limits with layout := 1001}, {limits with ranges := 4097},
    {limits with height := 241}, {limits with actions := 129},
    {limits with evaluation := 513}, {limits with nodes := 65537}
  ].all (fun s => !within s) = true := by decide +kernel

example : (total 998 0 [leaf]).layout = 1000 ∧ ¬ Within (total 999 0 [leaf]) := by
  simp [Within,limits,total]

def tower : Nat → Size
  | 0 => leaf
  | n+1 => node [tower n] true

example : (total 1 0 [tower 128]).actions = 128 ∧ (total 1 0 [tower 129]).actions = 129 ∧
    (tower 239).height = 240 ∧ (tower 240).height = 241 := by decide +kernel

def stacked : Nat → Size
  | 0 => leaf
  | n+1 => callSize (stacked n) []

example : (total 1 0 [stacked 249]).evaluation = 512 ∧
    (total 1 0 [stacked 250]).evaluation = 514 ∧
    (stacked 250).height = 2 := by decide +kernel

-- Repeated uses of one body must be charged independently.
example : (callSize (node [leaf,leaf]) [leaf,leaf]).nodes = 7 ∧
    (total 1 0 [node [leaf,leaf],callSize (node [leaf,leaf]) [],
      callSize (node [leaf,leaf]) []]).nodes = 13 := by decide +kernel

end B1.V1.Tests
