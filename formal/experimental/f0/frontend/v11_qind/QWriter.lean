import QWindows
import QTrace
import V11TwoQuote
import SymHint

/-! Untrusted. Infer the shape of a symbolic state from the source type and
one start. The kernel checks membership for every start and every landing. -/
open F0.V11 F0.V11.Sym F0.V11.Sym.Make F0.V11.QInd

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

def main (args : List String) : IO Unit := do
  let [file, model, out] := args | throw (.userError "usage: graph model out")
  let g ← graphFile file
  let .ok ctx := readB g model | throw (.userError "no behavior reading")
  let .ok all := behaviors g model | throw (.userError "no properties")
  let some start := ctx.program.starts.head? | throw (.userError "no start")
  let options : Options := {}
  let .ok (env, ty) := Make.stateType g model | throw (.userError "no state type")
  let .ok (s, sk) := (skeleton env options.cap options.span options.seq options.ints ty start "s").run {} |
    throw (.userError "no symbolic shape")
  let b : Box := ⟨s, ⟨sk.doms.toList, sk.facts.toList⟩⟩
  let p := ctx.program
  let f := ctx.temporal.fairness
  let js := b.next p
  let plan := propose b f
  let mut failures := []
  let mut paths : Option (List (Loop V)) := none
  IO.println s!"jobs\t{js.length}\t{(b.fairJobs f).length}\t{plan.measures.length}"
  for a in all.answers do
    let k := a.query.at_
    let some (t, j) := QInd.read g model k | continue
    if b.check p f j then IO.println s!"candidate\t{k.position}\t{k.index}"
    else if plan.check b p f j then IO.println s!"ranked\t{k.position}\t{k.index}"
    else
      if paths.isNone then paths := some (traces p f 300)
      let c := TwoContext.mk t [j]
      if let some l := (paths.getD []).find? (c.refutes j) then
        failures := (s!"{k.position}.{k.index}", Lean.Json.mkObj [("lasso", l.toJson)]) :: failures
        IO.println s!"counterexample\t{k.position}\t{k.index}"
      else IO.println s!"open\t{k.position}\t{k.index}"
  IO.FS.writeFile out (Lean.Json.mkObj [("shape", enc s), ("dom", enc b.dom),
    ("plan", at_ 0 [enc plan.holders, enc plan.measures]), ("properties", Lean.Json.mkObj failures)]).compress
