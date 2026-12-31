import MemoFeed
import V11RefineSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.MemoFeed.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``closedP, ``holdsP, ``violationP, ``exclusiveP] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def slot : Occurrence := ⟨2,0⟩
def v (n : Int) : V := .con 0 [.int n]

structure Input where
  graph : Surface.Graph
  model : String
  context : PastContext
  closed : Tree × List V

-- Only controls run the existing state traversal in place of the shared frontier.
def load (g : Surface.Graph) (m : String) : IO Input := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let .ok c := readP g m | throw (IO.userError s!"readP failed for {m}")
  let .closed vs := Search.exploreR c.older.refined 4096 | throw (IO.userError s!"cover failed for {m}")
  return ⟨g, m, c, build vs, vs⟩

-- Re-read the original graph independently of the producer and pass the
-- actual decision premises to the existing certificate theorems.
def checkKept (g : Surface.Graph) (m : String) (tree : Tree) (x : Kept) :
    Bool :=
  match rd : readP g m with
  | .error _ => false
  | .ok c =>
    if e : c.older.refined.steps.context.constraints.isEmpty = true then
    if f : c.older.refined.steps.properties.isEmpty = true then
    if a : c.base.starts.all tree.has = true then
    if d : clean c.base tree tree = true then
    if o : opensAll c.older.refined = true then
    if r : tree.every (goodR c.older.refined tree) = true then
    if h : provesP c slot tree x = true then
      let b : BoundP g m c.base.scope c := ⟨rd, rfl⟩
      let free := And.intro (List.isEmpty_iff.mp e) (List.isEmpty_iff.mp f)
      let _proof : SafeP g m c.base.scope [] [slot] := holdsP b (closedP b free a d o r) a d h
      true
    else false else false else false else false else false else false else false

def checkLoop (g : Surface.Graph) (m : String) (l : Loop V) (x : Miss) : Bool :=
  match rd : readP g m with
  | .error _ => false
  | .ok c =>
    if h : brokenP c slot l x = true then
      let b : BoundP g m c.base.scope c := ⟨rd, rfl⟩
      let _proof : ViolationP g m c.base.scope slot l := violationP b h
      true
    else false

def checked (i : Input) : Candidate → Bool
  | .inl x => checkKept i.graph i.model i.closed.1 x
  | .inr (l, x) => checkLoop i.graph i.model l x

def limits : Budget := ⟨4096,4096,4096,100000⟩

def probe (label : String) (want got : Bool) : IO Unit := do
  let detail := s!"{label} expected={want} actual={got}"
  unless want == got do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def produce (i : Input) (lim : Budget := limits) : IO Candidate := do
  match supply lim i.context i.closed with
  | .error why => throw (IO.userError s!"{i.model} refused {repr why}")
  | .ok e =>
    unless checked i e do throw (IO.userError s!"{i.model} failed independent replay")
    return e

def refusal (i : Input) (lim : Budget) (want : Stop) : IO Unit := do
  match supply lim i.context i.closed with
  | .ok e => throw (IO.userError s!"{i.model} expected {repr want}, got evidence (checked={checked i e})")
  | .error got =>
    let detail := s!"{i.model} expected={repr want} actual={repr got}"
    unless got = want do throw (IO.userError s!"FAIL {detail}")
    IO.println s!"PASS {detail}"

def exactLoop (i : Input) (stem : List Int) (head : Int) (tail : List Int) (at_ far : Nat) :
    IO (Loop V × Miss) := do
  let .inr (l, x) ← produce i | throw (IO.userError s!"{i.model} expected lasso")
  let expected : Loop V := ⟨stem.map v, v head, tail.map v⟩
  probe s!"{i.model} checked lasso {stem}/{head}::{tail} at={at_} far={far}" true
    (decide (l = expected) && x.at_ == at_ && x.far == far)
  return (l, x)

def checkpoint (g : Surface.Graph) : IO Unit := do
  let good ← load g "seen_before_ok"
  let bad ← load g "seen_before_bad"
  let .inl (.past hs) ← produce good | throw (IO.userError "expected histories")
  let some [last] := hs.find (v 2) | throw (IO.userError "expected one history at 2")
  probe "seen_before_ok checked histories at 0,1,2" true (last.now && hs.toList.length == 3)
  let (l, x) ← exactLoop bad [0,3] 2 [] 2 0
  probe "seen_before_bad wrong path" false (checked bad (.inr (⟨[v 0,v 1],v 2,[]⟩, x)))
  let some j := bad.context.at_ slot | throw (IO.userError "occurrence")
  let .always f := j.form | throw (IO.userError "past")
  let memo := f.memo j.reads l.run
  let forged : Histories :=
    .node (.node .leaf (v 0) [memo 0] .leaf) (v 2) [last] (.node .leaf (v 3) [memo 1] .leaf)
  probe "seen_before_bad only memo at 2 swapped" false (checked bad (.inl (.past forged)))
  refusal bad { limits with pairs := 2 } (.exhausted "pairs")
  refusal bad { limits with path := 2 } (.exhausted "path")

def pairs (g : Surface.Graph) : IO Unit := do
  for name in ["clean_prefix", "unbroken", "last_change", "preceded", "initial_or_safe",
      "after_start", "excluded", "both_seen", "alternative", "direct"] do
    let good ← load g (name ++ "_ok")
    let bad ← load g (name ++ "_bad")
    let a ← produce good
    let b ← produce bad
    probe s!"{good.model} checked histories" true (match a with | .inl (.past _) => true | _ => false)
    probe s!"{bad.model} checked violation" true (match b with | .inr _ => true | _ => false)

def histories (g : Surface.Graph) : IO Unit := do
  let fork ← load g "fork_case"
  let .inl (.past hs) ← produce fork | throw (IO.userError "expected positive fork")
  let some [a, b] := hs.find (v 2) | throw (IO.userError "expected two memories at 2")
  probe "fork holds with two distinct memories at 2" true (a.now && b.now && !a.same b)
  let some [start] := hs.find (v 0) | throw (IO.userError "expected start")
  let some [one] := hs.find (v 1) | throw (IO.userError "expected one")
  let some [three] := hs.find (v 3) | throw (IO.userError "expected three")
  let merged : Histories := .node (.node .leaf (v 0) [start] (.node .leaf (v 1) [one] .leaf))
    (v 2) [a] (.node .leaf (v 3) [three] .leaf)
  probe "fork loses one memory" false (checked fork (.inl (.past merged)))
  refusal fork { limits with pairs := 4 } (.exhausted "pairs")
  for name in ["stutter_case", "weak_case"] do
    let i ← load g name
    let (l, _) ← exactLoop i [0,1,2] 2 [] 3 0
    probe s!"{name} still true before stutter" false (checked i (.inr (l, ⟨2,0⟩)))
  refusal (← load g "fault_case") limits .fault
  refusal (← load g "gap_case") limits .gap
  refusal (← load g "two_cases") limits .unsupported
  refusal (← load g "fair_case") limits .unsupported
  refusal { fork with closed := (fork.closed.1, fork.closed.2.drop 1) } limits .cover
  refusal fork { limits with work := 0 } (.exhausted "starts")

def dues (g : Surface.Graph) : IO Unit := do
  for name in ["on_time_ok", "respond_again_ok"] do
    let i ← load g name
    let .inl (.due d) ← produce i | throw (IO.userError "expected ranks")
    probe s!"{name} checked rank bound" true (d.changes == 1)
    probe s!"{name} altered bound" false (checked i (.inl (.due { d with changes := 2 })))
  let _ ← exactLoop (← load g "on_time_bad") [0,3] 2 [] 0 2
  let _ ← exactLoop (← load g "respond_again_bad") [0,1,3] 2 [] 1 2
  pure ()

def cycleOnly (g : Surface.Graph) : IO Unit := do
  let i ← load g "on_time_bad"
  let (l, x) ← exactLoop i [0,3] 2 [] 0 2
  let [j] := i.context.judged | throw (IO.userError "missing deadline")
  let .within k _ goal := j.form | throw (IO.userError "wrong formula")
  let n := changed l.run x.at_ x.far
  probe "only cycle witnesses miss at bound two" true
    (k == 2 && n == k && l.cycle.all fun w => !goal.now (j.reads · w))
  probe "without cycle arm" false (Nat.blt k n)
  probe "parked at 3 despite enabled change" false (checked i (.inr (⟨[v 0],v 3,[]⟩, ⟨0,1⟩)))
  probe "miss ends before cycle" false (checked i (.inr (l, ⟨0,1⟩)))
  refusal i { limits with avoid := 2 } (.exhausted "avoid")
  refusal i { limits with path := 2 } (.exhausted "path")

def moreDeadlines (g : Surface.Graph) : IO Unit := do
  let parked ← load g "parked_case"
  let _ ← exactLoop parked [] 0 [] 0 0
  let fake : Deadline := ⟨1, .node .leaf (v 0) 0 .leaf⟩
  probe "parked non-goal with forged zero rank" false (checked parked (.inl (.due fake)))
  let _ ← exactLoop (← load g "cycle_case") [0] 1 [0] 1 2
  let long ← load g "long_case"
  let .inr (l, x) ← produce long | throw (IO.userError "expected late trigger")
  probe "trigger beyond old cutoff" true
    (l.stem.length == 1001 && l.head.same (v 1001) && x.at_ == 1001 && x.far == 0)
  refusal long { limits with path := 1001 } (.exhausted "path")

end F0.V11.Compiled.MemoFeed.Controls

open F0.V11.Compiled.MemoFeed.Controls in
def main : IO Unit := do
  let g ← fixture "history_pairs.spock"
  checkpoint g
  pairs g
  dues g
  let extra ← fixture "extra.spock"
  histories extra
  cycleOnly (← fixture "within.spock")
  moreDeadlines extra
