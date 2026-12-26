import QWindows
import QLearn
import QTrace
import V11TwoQuote
import SymHint

/-! Untrusted. Infer the shape of a symbolic state from the source type and
one start. The kernel checks membership for every start and every landing. -/
open F0.V11 F0.V11.Sym F0.V11.Sym.Make F0.V11.QInd

/-- A finite element type suggests a queue with no duplicates. This is
only a candidate invariant. Check each start and every update independently
and stay within the ordinary limit on a finite cell's domain. -/

def orders : Nat → List V → List (List V)
  | 0, _ => [[]]
  | n+1, us => [] :: us.flatMap fun a => (orders n (us.filter (!a.same ·))).map (a :: ·)

def makeBox (env : Env) (o : Options) (ty : Ty) (sample : V) : StateT Skeleton (Except String) Sv := do
  let .data i := ty | throw "expected record"
  let .ok [fs] := signature env i | throw "record type"
  let .con 0 vs := sample | throw "record value"
  let mut fields := []
  for ((name,t),v) in fs.zip vs do
    match t with
    | .seq a =>
      let some keys := valuesOf env o.cap a | throw "open element type"
      let mut count := 1
      for i in List.range keys.length do
        count := 1 + (i+1) * count
        if count > o.cap then throw "sequence exceeds cell budget"
      fields := (← newCell (.fin ((orders keys.length keys).map V.list)) name) :: fields
    | _ => fields := (← skeleton env o.cap o.span o.seq o.ints t v name) :: fields
  return .con 0 fields.reverse

/-- Compare serializations only to propose a match. The kernel checks the
original Lean terms, even for equal serializations. -/
def matching (js : List QInd.Job) (u : QInd.Job) : Option Nat :=
  let key := fun (t : QInd.Job) => (enc t.env,enc t.act)
  (js.zipIdx.find? fun (v,_) => Nat.ble v.fuel u.fuel && key v == key u).map Prod.snd

def share (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) : Option (List (Option Nat)) := do
  guard (b.setup p f j)
  let q := common p.prog f.table
  let r := common f.table p.prog
  guard (enc q.funcs == enc r.funcs && enc q.acts == enc r.acts && enc q.defs == enc r.defs)
  let js := b.next p
  let links ← (b.fairJobs f).mapM fun x => do
    let hit := matching js x.2
    guard (hit.isSome || b.legal p f direct x)
    return hit
  guard (js.all (b.shared p f j))
  return links

def refineBox (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) :
    Option (Restriction × MatchPlan) := do
  guard (b.setup p f j && b.covered j)
  let a ← Infer.pairJobs b p f
  let r ← Infer.restrict b p
  guard (p.starts.all (b.initial r))
  guard ((b.next p).zipIdx.all (b.runAt r p f a))
  return (r,a)

def fields : Nat → Sv → List (QInd.Path × Nat)
  | 0, _ => []
  | _+1, .cell i => [([], i)]
  | n+1, .list vs | n+1, .con _ vs =>
    vs.zipIdx.flatMap fun (s,i) => (fields n s).map fun (tail,k) => (i :: tail,k)
  | _, _ => []

def propose (b : Box) (f : Fairness) : Plan := Id.run do
  let mut paths := []
  for (path, i) in fields sameDepth b.shape do
    let some (.fin vs) := b.dom.doms[i]? | continue
    let keys := toSet (vs.flatMap QInd.items)
    if !keys.isEmpty then paths := (path, keys) :: paths
  let mut hs := []
  for (path, _) in paths do
    if let some k := f.clauses.find? (releases b f path) then hs := (path, k.act) :: hs
  let mut ms := []
  for (path, keys) in paths do
    if hs.any (fun h => h.1 == path) then continue
    for k in f.clauses.filter (·.strong) do
      let jobs := (b.fair f k).zipIdx
      let found := keys.filterMap fun x =>
        (jobs.find? fun (t,_) => opens b f path hs x t).map fun (_,i) => (x,i)
      if found.length == keys.length then
        ms := (path, k.act, found) :: ms
        break
  return ⟨hs, ms⟩

def encodeStages (ds : List Infer.Proposal) : Lean.Json := Lean.Json.mkObj <|
  [("cases",enc ds.length)] ++ ds.zipIdx.flatMap fun (d,i) =>
    let ranks := d.region.stages.map fun s => at_ 0 [enc s.path,enc s.levels,enc s.clause]
    [(s!"dom{i}",enc d.dom), (s!"pairs{i}",enc d.region.pairs), (s!"stages{i}",Lean.toJson ranks),
     (s!"links{i}",enc d.jobs.links), (s!"fuel{i}",enc d.jobs.fuel)]

def main (args : List String) : IO Unit := do
  let [file, model, out] := args | throw (.userError "usage: graph model out")
  let g ← graphFile file
  let .ok ctx := readB g model | throw (.userError "no behavior reading")
  let .ok all := behaviors g model | throw (.userError "no properties")
  let some start := ctx.program.starts.head? | throw (.userError "no start")
  let options : Options := {}
  let .ok (env, ty) := Make.stateType g model | throw (.userError "no state type")
  let ordinary := (skeleton env options.cap options.span options.seq options.ints ty start "s").run {}
  let .ok (s, sk) := (ordinary <|> (makeBox env options ty start).run {}) |
    throw (.userError "no symbolic shape")
  let b : Box := ⟨s, ⟨sk.doms.toList, sk.facts.toList⟩⟩
  let p := ctx.program
  let f := ctx.temporal.fairness
  let js := b.next p
  let plan := propose b f
  let mut properties := []
  let mut region := []
  let mut paths : Option (List (Loop V)) := none
  IO.println s!"jobs\t{js.length}\t{(b.fairJobs f).length}\t{plan.measures.length}"
  for a in all.answers do
    let k := a.query.at_
    let some (t, j) := QInd.read g model k | continue
    if let some links := share b p f j then
      properties := (s!"{k.position}.{k.index}", Lean.Json.mkObj [("links", Lean.toJson links)]) :: properties
      IO.println s!"shared\t{k.position}\t{k.index}"
    else if b.check p f j then IO.println s!"candidate\t{k.position}\t{k.index}"
    else if let some (r,a) := refineBox b p f j then
      region := [("exclusions",enc r.pairs), ("keys",enc r.keys),
                 ("fuel",enc a.fuel), ("links",enc a.links)]
      IO.println s!"region\t{k.position}\t{k.index}"
    else if plan.check b p f j then IO.println s!"ranked\t{k.position}\t{k.index}"
    else
      if paths.isNone then paths := some (traces p f 300)
      let c := TwoContext.mk t [j]
      if let some l := (paths.getD []).find? (c.refutes j) then
        properties := (s!"{k.position}.{k.index}", Lean.Json.mkObj [("lasso", l.toJson)]) :: properties
        IO.println s!"counterexample\t{k.position}\t{k.index}"
      else if let some ds := Infer.proposeStages (fields sameDepth b.shape) b t j then
        IO.FS.writeFile s!"stages{k.position}_{k.index}.json" (encodeStages ds).compress
        IO.println s!"staged\t{k.position}\t{k.index}"
      else IO.println s!"open\t{k.position}\t{k.index}"
  IO.FS.writeFile out (Lean.Json.mkObj (region ++ [("shape", enc s), ("dom", enc b.dom),
    ("plan", at_ 0 [enc plan.holders, enc plan.measures]), ("properties", Lean.Json.mkObj properties)])).compress
