import OddsCheck
import Std.Data.TreeMap

/-! Untrusted proposals for one full chance question. No checker imports
this file. Only checkOdds can produce an accepted answer. -/
namespace F0.V11.Compiled.OddsFeed

open Surface (Graph)

structure Budget where
  states : Nat
  transitions : Nat
  bytes : Nat
  passes : Nat
  rankDepth : Nat
  deriving Repr

inductive Limit where
  | states | transitions | bytes | passes | rankDepth | evaluation | nesting
  deriving Repr, DecidableEq

inductive Stop where
  | refused (why : OddsError)
  | exhausted (which : Limit)
  | inconsistent
  | defect (why : OddsError)
  deriving Repr, DecidableEq

structure Candidate where
  slot : Occurrence
  question : Question
  evidence : OddsEvidence

private abbrev Job := StateT Budget (Except Stop)

private def gap : SourceSem.Gap → Stop
  | .fuel => .exhausted .evaluation
  | _ => .refused .gap

private def charge (n : Nat) : Job Unit := do
  let b ← get
  if n > b.bytes then throw (.exhausted .bytes)
  set { b with bytes := b.bytes - n }

/- Typed output accounting, independent of transport. One byte each for
outcome and question, base-128 occurrence fields, three empty roots. Per
insert one node tag and one extra leaf tag, the V11 Wire value and (for
a rank) a natural. A refutation carries one further value. -/
private def number (n : Nat) : Job Unit := charge (n.log2 / 7 + 1)

private def value : Nat → V → Job Unit
  | 0, _ => throw (.exhausted .nesting)
  | d + 1, v => do
    charge 1
    match v with
    | .bool _ => pure ()
    | .int (.ofNat n) | .int (.negSucc n) => number n
    | .con k xs =>
      number k
      number xs.length
      for x in xs do value d x
    | .list xs =>
      number xs.length
      for x in xs do value d x

private def transition : Job Unit := do
  let b ← get
  if b.transitions == 0 then throw (.exhausted .transitions)
  set { b with transitions := b.transitions - 1 }

private def evaluated {α} : SourceSem.Res α → Job α
  | .ok x => pure x
  | .gap g => throw (gap g)
  | .fault => throw (.refused .concreteFault)

/- Preflight only the solo shapes admitted by V11Prob.chancy. Charge
each enabled outcome BEFORE running the return expressions or constructing
the row. As in Program.rows, a top-level arms node consumes one fuel unit.
Source loading and a single V11 expression evaluation are primitives. -/
private def reserveArm (p : Prog) : Nat → List V → Act → Job Unit
  | 0, _, _ => throw (.exhausted .evaluation)
  | n + 1, env, a => do
    match a with
    | .require test rest =>
      match ← evaluated (eval p n env test) with
      | .bool true => reserveArm p n env rest
      | .bool false => pure ()
      | _ => throw (.refused .gap)
    | .let_ expr rest =>
      let x ← evaluated (eval p n env expr)
      reserveArm p n (x :: env) rest
    | .ret _ => transition
    | .any dom (.ret _) =>
      for _ in (← evaluated (elements (eval p n env dom))) do transition
    | _ => throw (.refused .family)

private def reserve (p : Program) (v : V) : Job Unit := do
  match nth p.prog.acts p.next with
  | some (.arms arms) => for a in arms do reserveArm p.prog armFuel [v] a
  | some a => reserveArm p.prog (armFuel + 1) [v] a
  | none => throw .inconsistent

-- Each nonempty choice gets its own serial, including singleton waits.
-- Several outcomes of the same choice may lead to the same destination.
private structure Arc where
  src : Nat
  arm : Nat

private structure Network where
  ids : Std.TreeMap V Nat V.cmp := ∅
  states : Array V := #[]
  incoming : Array (List Arc) := #[]
  goal : Array Bool := #[]
  counts : Array Nat := #[]
  arms : Nat := 0

private def intern (net : Network) (v : V) : Job (Nat × Network) := do
  if let some i := net.ids.get? v then return (i, net)
  let b ← get
  if b.states == 0 then throw (.exhausted .states)
  set { b with states := b.states - 1 }
  charge 2
  value 128 v
  let i := net.states.size
  let next := { net with
    ids := net.ids.insert v i
    states := net.states.push v
    incoming := net.incoming.push [] }
  return (i, next)

/- FamilyControls.cover calls exploreR, which checks a whole batch after
insertion and exposes no raw edge or byte budget. Instead use its BFS
order with a bounded queue and index the original Program.choices once. -/
private def explore (p : Program) (j : JudgedD) : Job Network := do
  let cap := (← get).states
  let mut net : Network := {}
  for v in p.starts do net := (← intern net v).2
  for i in [:cap] do
    if i == net.states.size then break
    let some v := net.states[i]? | throw .inconsistent
    let before := (← get).transitions
    reserve p v
    if let some reason := stateErrorD p v then throw (.refused reason)
    let goal ← match j.truth v with
      | .ok x => pure x
      | .gap why => throw (gap why)
      | .fault => throw (.refused .goalFault)
    let choices := p.choices v
    let mut raw := 0
    for outcomes in choices do
      let arc := Arc.mk i net.arms
      net := { net with arms := net.arms + 1 }
      for w in outcomes do
        let (k, updated) ← intern net w
        net := { updated with incoming := updated.incoming.modify k (arc :: ·) }
        raw := raw + 1
    unless raw + (← get).transitions == before do throw .inconsistent
    net := { net with goal := net.goal.push goal, counts := net.counts.push choices.length }
  unless net.goal.size == net.states.size do throw .inconsistent
  return net

private def pass : Job Unit := do
  let b ← get
  if b.passes == 0 then throw (.exhausted .passes)
  set { b with passes := b.passes - 1 }

private abbrev Ranks := Array (Option Nat)

private def rankAt (r : Ranks) (i : Nat) : Option Nat := r[i]?.join

private def addRank (net : Network) (i n : Nat) : Job Unit := do
  if n > (← get).rankDepth then throw (.exhausted .rankDepth)
  let some v := net.states[i]? | throw .inconsistent
  charge 2
  value 128 v
  number n

/- A pass seeds a table or expands one nonempty reverse frontier. For
draws, one lower outcome is needed in EACH scheduler arm. For leads, one
lower outcome anywhere suffices. Each arm pays its source at most once.
The rank is the wave of discovery, with targets at depth zero. -/
private def ranks (net : Network) (universal : Bool) (target allowed : Nat → Bool) :
    Job Ranks := do
  pass
  let mut known : Ranks := Array.replicate net.states.size none
  let mut wave : List Nat := []
  for i in [:net.states.size] do
    if target i then
      addRank net i 0
      known := known.setIfInBounds i (some 0)
      wave := i :: wave
  let mut need := net.counts
  let mut hit := Array.replicate net.arms false
  for n in [:net.states.size] do
    if wave.isEmpty then break
    pass
    let mut next : List Nat := []
    for i in wave do
      let some incoming := net.incoming[i]? | throw .inconsistent
      for a in incoming do
        if (rankAt known a.src).isSome || !allowed a.src then continue
        if universal then
          let some paid := hit[a.arm]? | throw .inconsistent
          if paid then continue
          hit := hit.setIfInBounds a.arm true
          let some left := need[a.src]? | throw .inconsistent
          need := need.setIfInBounds a.src (left - 1)
          if left != 1 then continue
        addRank net a.src (n + 1)
        known := known.setIfInBounds a.src (some (n + 1))
        next := a.src :: next
    wave := next
  unless wave.isEmpty do throw .inconsistent
  return known

-- Emit balanced trees in V.cmp order after all entries have been charged.
private def balanced {α β} (xs : Array α) (empty : β) (node : β → α → β → β) :
    Nat → Nat → Nat → Job β
  | 0, _, _ => throw (.exhausted .nesting)
  | d + 1, lo, hi => do
    if lo ≥ hi then return empty
    let mid := (lo + hi) / 2
    let some x := xs[mid]? | throw .inconsistent
    let l ← balanced xs empty node d lo mid
    let r ← balanced xs empty node d (mid + 1) hi
    return node l x r

private def emit (xs : Array (V × Nat)) (r : Ranks) : Job (Map Nat) :=
  let entries := xs.filterMap fun (v, i) => (rankAt r i).map (v, ·)
  balanced entries .leaf (fun l x z => .node l x.1 x.2 z) 128 0 entries.size

private def supply (p : Program) (j : JudgedD) : Job Candidate := do
  charge 5
  number j.at_.position
  number j.at_.index
  let net ← explore p j
  let goal := fun (i : Nat) => net.goal[i]?.getD false
  let draws ← match j.ask with
    | .positivelyExists => pure #[]
    | _ => ranks net true goal (fun _ => true)
  let leads ← match j.ask with
    | .positivelyAll => pure #[]
    | .positivelyExists => ranks net false goal (fun _ => true)
    | .almostSurely => ranks net false (fun i => (rankAt draws i).isNone) (fun i => !goal i)
  let xs := net.ids.toList.toArray
  let cover ← balanced xs Tree.leaf (fun l x r => .node l x.1 r) 128 0 xs.size
  let odds := Odds.mk (← emit xs draws) (← emit xs leads)
  let bad := p.starts.find? fun v => !odds.value v j.ask
  if let some v := bad then value 128 v
  return ⟨j.at_, j.ask, cover, odds, bad⟩

/-- Resolve from the original graph. Describing the single occurrence as
covered tests scope only. Neither possible outcome can discharge expect. -/
def propose (g : Graph) (m : String) (b : Budget) : Except Stop Candidate := do
  if let some why := settingsD g m then throw (.refused why)
  let c ← match readD g m with
    | .error (.gap why) => throw (gap why)
    | .error why => throw (.refused (loadErrorD why))
    | .ok c => pure c
  if let some why := selectionD c then throw (.refused why)
  let [j] := c.judged | throw .inconsistent
  unless ProbStatementV11.describes g m .Full [] none [] (askedD g m) [] [] [j.at_]
      c.base.scope (.holds [j.at_]) do throw (.refused .omitted)
  return (← (supply c.base j).run b).1

/-- No fallback. Any rejection after successful production is a defect. -/
def submit (g : Graph) (m : String) (b : Budget) (x : Candidate) : Except Stop OddsDecision :=
  match checkOdds g m x.slot x.question ⟨b.states, b.transitions⟩ x.evidence with
  | .refused why => .error (.defect why)
  | answer => .ok answer

def check (g : Graph) (m : String) (b : Budget) : Except Stop OddsDecision := do
  submit g m b (← propose g m b)

end F0.V11.Compiled.OddsFeed
