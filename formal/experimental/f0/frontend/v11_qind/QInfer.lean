import QGrouped
import SymHint

/-! Untrusted inference. Candidate pairs use an enumeration and a payload
with a nullary alternative in the same record. Only the step proof may
exclude a pair. No source labels or field names enter the search. -/
namespace F0.V11.QInd.Infer
open Sym Sym.Make

def tags (b : Box) : Nat → Sv → List FactPair
  | 0,_ => []
  | n+1,.con _ xs => Id.run do
    let mut out := xs.flatMap (tags b n)
    for x in xs do
      let .cell i := x | continue
      let some (.fin as) := nth b.dom.doms i | continue
      if !(as.all fun | .con _ [] => true | _ => false) then continue
      for y in xs do
        let .cell j := y | continue
        let some (.fin bs) := nth b.dom.doms j | continue
        if !(bs.any fun | .con _ [_] => true | _ => false) then continue
        for v in as do
          for w in bs do
            let .con _ [] := w | continue
            out := ((i,v), (j,w)) :: out
    return out
  | n+1,.list xs => xs.flatMap (tags b n)
  | _,_ => []

def test (b : Box) (p : Program) (t : QInd.Job) (c : Cube) : Sx Bool :=
  after p.prog t c fun w =>
    let σ := extract c sameDepth b.shape w
    match (b.dom.doms.zip σ).find? (fun (d,v) => !enrolled c σ d v) with
    | some (_,v) => undecided c [v]
    | _ => .ok true
def change (c : Cube) (i : Nat) (test : Cube → Sx Bool) (k : Nat) : Bool :=
  k != i && (c.casesOf k).any fun ds => ds.any fun (_,d) =>
    match test d with
    | .need w => splitIndex w != some i
    | _ => true

def leaves (b : Box) (p : Program) (t : QInd.Job) (keys : List Nat) :
    Nat → Cube → List (Cube × Option (List (List Sv)))
  | 0,c => [(c,none)]
  | n+1,c => Id.run do
    match test b p t c with
    | .ok true =>
      let .done ws false := t.tryRun p.prog c | return [(c,none)]
      return if ws.isEmpty then [] else [(c,some (ws.map (extract c sameDepth b.shape)))]
    | .need why =>
      let some i := splitIndex why | return [(c,none)]
      let k := (keys.find? (change c i (test b p t))).getD i
      let some ds := c.casesOf k | return [(c,none)]
      return ds.flatMap fun (_,d) => leaves b p t [] n d
    | _ => return [(c,none)]

/-- Prefer a possible map key only where deciding that scalar actually
changes the next split. Two different enum types can have identical tags. -/
def selectors (b : Box) (p : Program) : List Nat := Id.run do
  let s := b.shape
  let ks := ((s.fields blank).map Prod.snd).getD []
  let keys := ks.filterMap fun
    | .cell i => match nth b.dom.doms i with
      | some (.fin vs) => if ks.any (fun x => match x.elems blank with
        | some as => (as.filterMap (fun a => (entry blank a).map Prod.fst) |>.map enc) == vs.map enc
        | _ => false) then some i else none
      | _ => none
    | _ => none

  return keys.filter fun k => (b.next p).any fun t =>
    match test b p t b.dom with
    | .need w => (splitIndex w).any (fun i => change b.dom i (test b p t) k)
    | _ => false

/-- First eliminate candidate exclusions that are not preserved. Then
start with those needed to rule out faults and keep the ones needed to
prove that smaller family by induction. -/
def restrict (b : Box) (p : Program) : Option Restriction := do
  let mut ps := (tags b sameDepth b.shape).filter (fun x => p.starts.all fun v =>
    exclude blank (extract blank sameDepth b.shape (.val v)) [] x)
  guard (!ps.isEmpty)
  let keys := selectors b p
  let rows := (b.next p).flatMap fun t => leaves b p t keys (b.dom.doms.length+1) b.dom
  for _ in List.range (ps.length + 1) do
    let ns := ps.filter fun x => rows.all fun (c,ws) =>
      impossible c ps || (ws.getD []).all fun σ => keeps c σ ps x
    if ps.length == ns.length then break
    ps := ns
  let mut need := []
  for _ in List.range (ps.length + 1) do
    let mut more := need
    for (c,ws) in rows do
      if impossible c more then continue
      if let some x := ps.find? (fun (x,y) => old c x && old c y) then
        if ws.isNone || (ws.getD []).any (fun σ => need.any fun y => !(keeps c σ more y)) then
          more := x :: more
        continue
      for σ in ws.getD [] do
        for x in need do
          if keeps c σ more x then continue
          if let some y := ps.find? (fun y => exclude c σ [y] x) then more := y :: more
    if need.length == more.length then break
    need := more
  guard (!need.isEmpty)
  return ⟨need,keys,[]⟩

def pairJobs (b : Box) (p : Program) (f : Fairness) : Option MatchPlan := do
  let js := b.next p
  let grouped := b.grouped f
  let fuel := (js ++ grouped).foldl (fun n t => min n t.fuel) budget
  let compare := fun (t : QInd.Job) => (enc t.env,enc t.act)
  let indexed := (js.map compare).zipIdx
  let links ← grouped.mapM fun u => do
    let key := compare u
    let (_,i) ← indexed.find? (fun x => x.1 == key)
    return i
  return ⟨fuel,links⟩

end F0.V11.QInd.Infer
