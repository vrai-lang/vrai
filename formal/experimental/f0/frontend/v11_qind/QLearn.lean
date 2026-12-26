import QPairs
import QStages

/-! Infer a finite countdown at the field read by a response. For each
candidate clause, peel off the values that must go to the goal, then
those that must go to values already peeled off. Only the checker relies
on actual action outcomes, fairness and the resulting rank. -/
namespace F0.V11.QInd.Infer
open Sym Sym.Make

/-- Collect the missing pairs needed to make an obligation hold. -/
def seek (xs : Facts) (a : Pairs) (test : Cube → Sx Bool) :
    Nat → Cube → Option (List Ban)
  | 0, _ => none
  | n+1, c => do
    match test c with
    | .ok true => return []
    | .need reason =>
      let ds ← (splitIndex reason).bind c.casesOf
      return (← ds.mapM (fun (_,d) => seek xs a test n d)).flatten
    | _ => return [← ban a (fixed xs c)]

def measure (xs : Facts) (a : Pairs) (b : Box) (f : Fairness) (j : JudgedTwo)
    (y : Nat) (path : Path) (pending : List (V × Cube)) (k : Clause) (idx : Nat) :
    Option (Stage × List Ban) := do
  let mut rest := pending
  let mut levels := []
  let mut need := []
  for n in [:pending.length] do
    let trial : Stage := ⟨path,levels ++ rest.map (fun (v,_) => (v,n+1)),idx⟩
    let mut left := []
    for (v,c) in rest do
      if let some bans := seek xs a (trial.test b f j y k) (c.doms.length+1) c then
        levels := (v,n+1) :: levels
        need := bans ++ need
      else left := (v,c) :: left
    guard (left.length < rest.length)
    if left.isEmpty then return (⟨path,levels,idx⟩,need)
    rest := left
  none

def noIncrease (xs : Facts) (a : Pairs) (rs : List Row) (cell : Nat) (s : Stage)
    (seeds : List Ban) : Option (List Ban) := do
  let mut need := seeds
  for r in rs do
    for (x,u) in r.writes do
      let (i,v) ← xs[x]?
      if i != cell then continue
      for ((j,w),y) in xs.toList.zipIdx do
        if j != i || s.lookup w == 0 || s.lookup v ≤ s.lookup w then continue
        let g := y :: (r.guard_ ++ u.toList)
        if g.any fun z => z != y && xs[z]?.map Prod.fst == some i then continue
        need ← requireBan a g need
  return need

def learn (xs : Facts) (a : Pairs) (rs : List Row) (b : Box) (f : Fairness)
    (paths : List (Path × Nat)) (j : JudgedTwo) (part : Form Nat) :
    Option (Stage × List Ban) := do
  let .leadsTo (.atom _) (.atom y) := part | none
  let .need why := atom j y b.dom b.shape | none
  let i ← splitIndex why
  let (path,_) ← paths.find? (fun (_,k) => k == i)
  let cases_ ← b.dom.casesOf i
  let mut pending := []
  for (v,c) in cases_ do
    let .ok done_ := atom j y c b.shape | none
    if !done_ then pending := (v,c) :: pending
  for (k,idx) in f.clauses.zipIdx do
    if let some (s,seeds) := measure xs a b f j y path pending k idx then
      if let some bans := noIncrease xs a rs i s seeds then return (s,bans)
  none

structure Proposal where
  dom : Cube
  region : Restriction
  jobs : MatchPlan

def attempt (paths : List (Path × Nat)) (b : Box) (t : TemporalContext) (j : JudgedTwo) :
    Option Proposal := do
  let p := (slice t b).base
  let f := t.fairness
  guard (b.basic p j)
  let jobs ← pairJobs b p f
  let xs ← factList b
  let rs := rows xs b p
  let a := propagate xs b p rs
  let plans ← j.form.conjuncts.mapM (learn xs a rs b f paths j)
  let ps ← support xs a rs (plans.flatMap Prod.snd)
  let r : Restriction := ⟨ps,[],plans.map Prod.fst⟩
  guard (p.starts.all (b.initial r) && b.staged f r j)
  guard ((b.next p).zipIdx.all (b.runAt r p f jobs))
  return ⟨b.dom,r,jobs⟩

def proposeStages (paths : List (Path × Nat)) (b : Box) (t : TemporalContext) (j : JudgedTwo) :
    Option (List Proposal) := do
  guard (j.form.conjuncts.all fun
    | .leadsTo (.atom _) (.atom y) => match atom j y b.dom b.shape with
      | .need w => (splitIndex w).isSome
      | _ => false
    | _ => false)
  let some i := (selectors b t.base).head? | return [← attempt paths b t j]
  let cases_ ← b.dom.casesOf i
  let bs := (cases_.map (fun (_,c) => {b with dom:=c})).filter fun d =>
    !(slice t d).base.starts.isEmpty
  guard (!bs.isEmpty && t.base.starts.all (fun v => bs.any fun d => d.accepts blank (.val v)))
  bs.mapM fun d => attempt paths d t j

end F0.V11.QInd.Infer
