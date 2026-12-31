import ProductFeed
import V11RefineSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ProductFeed.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``closedT, ``holdsT, ``violationT, ``closedB, ``propertyB, ``seesB, ``seesB_plain, ``violationB] do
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

def v (n : Int) : V := .con 0 [.int n]
def jump : Loop V := ⟨[], v 0, [v 2]⟩
def slot : Occurrence := ⟨3,0⟩
def limits : Budget := {}

-- The existing traversal is confined to controls on this base.
def cover (c : RefineContext) : IO (Tree × List V) := do
  let .closed vs := Search.exploreR c 4096 | throw (IO.userError "cover failed")
  return (build vs, vs)

structure Input where
  graph : Surface.Graph
  model : String
  ctx : TemporalContext
  closed : Tree × List V

def load (g : Surface.Graph) (m : String) : IO Input := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed {m}")
  let .ok c := readT g m | throw (IO.userError s!"readT failed {m}")
  return ⟨g, m, c, ← cover c.refined⟩

-- Re-read the source and replay through the certificate predicates,
-- independently of every choice made by the producer.
def checkT (i : Input) (k : Occurrence) (e : Candidate) : Bool :=
  match rd : readT i.graph i.model with
  | .error _ => false
  | .ok c =>
    let b : BoundT i.graph i.model c.base.scope c := ⟨rd, rfl⟩
    let t := i.closed.1
    match e with
    | .inl p =>
      if f : c.refined.steps.context.constraints.isEmpty = true then
      if g : c.refined.steps.properties.isEmpty = true then
      if a : c.base.starts.all t.has = true then
      if d : clean c.base t t = true then
      if o : opensAll c.refined = true then
      if r : t.every (goodR c.refined t) = true then
      if h : proves c k t p = true then
        let free := And.intro (List.isEmpty_iff.mp f) (List.isEmpty_iff.mp g)
        let _proof := closedT b free a d o r h
        let prior := (safeT_nil b).mpr (closedR (boundR_of_boundT b) free a d o r)
        let _step := holdsT b prior a d h
        true
      else false else false else false else false else false else false else false
    | .inr l =>
      if h : brokenT c k l = true then
        let _proof := violationT b h
        true
      else false

def probe (label : String) (want got : Bool) : IO Unit := do
  let detail := s!"{label} expected={want} actual={got}"
  unless want == got do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def produce (i : Input) (k : Occurrence := slot) : IO Candidate := do
  match temporal limits i.ctx i.closed with
  | .error why => throw (IO.userError s!"{i.model} refused {repr why}")
  | .ok e =>
    unless checkT i k e do throw (IO.userError s!"{i.model} failed independent replay")
    return e

def refuse (i : Input) (b : Budget) (want : Stop) : IO Unit := do
  match temporal b i.ctx i.closed with
  | .ok e => throw (IO.userError s!"{i.model} expected refusal, checked={checkT i slot e}")
  | .error got =>
    let detail := s!"{i.model} budget(v,n,a,w,p,b,u)=({b.vectors},{b.nodes},{b.arcs},{b.work},{b.pieces},{b.bytes},{b.units}) expected={repr want} actual={repr got}"
    unless got = want do throw (IO.userError s!"FAIL {detail}")
    IO.println s!"PASS {detail}"

def checkpoint (g : Surface.Graph) : IO Unit := do
  let good ← load g "arrives_ok"
  let .inl p ← produce good | throw (IO.userError "expected proof")
  probe "linear:35 arrives_ok checked nonempty proof" true (!p.ways.toList.isEmpty && !p.arcs.isEmpty)
  refuse good { limits with vectors := 1 } (.exhausted "vectors")
  IO.println "CHECKPOINT arrives_ok"
  let [(u, a), (w, b)] := p.ways.toList | throw (IO.userError "expected two ways")
  let one := match a with
    | .loop _ => Map.node .leaf u a .leaf
    | .step .. => Map.node .leaf w b .leaf
  probe "missing one of two ways" false (checkT good slot (.inl { p with ways := one }))
  probe "missing arc" false (checkT good slot (.inl { p with arcs := p.arcs.drop 1 }))
  let bad ← load g "arrives_bad"
  let .inr l ← produce bad | throw (IO.userError "expected lasso")
  probe "linear:36 arrives_bad [0,2] return 0" true (decide (l = jump))
  let some wrong := Loop.of l.states (.back 1) | throw (IO.userError "expected valid index")
  probe "wrong return index 1" false (checkT bad slot (.inr wrong))

def limitsT (g : Surface.Graph) : IO Unit := do
  let good ← load g "arrives_ok"
  refuse good { limits with nodes := 0 } (.exhausted "nodes")
  refuse good { limits with arcs := 0 } (.exhausted "arcs")
  refuse good { limits with work := 0 } (.exhausted "work")
  refuse good { limits with pieces := 0 } (.exhausted "pieces")
  refuse good { limits with bytes := 0 } (.exhausted "bytes")
  refuse good { limits with units := 0 } (.exhausted "units")
  refuse { good with closed := (good.closed.1, good.closed.2.drop 1) } limits .cover
  let bad ← load g "arrives_bad"
  -- Interrupt an unfinished product and then a complete product whose
  -- bare continuation search still needs the same shared allowances.
  refuse bad { limits with nodes := 1 } (.exhausted "nodes")
  refuse bad { limits with arcs := 1 } (.exhausted "arcs")
  refuse good { limits with vectors := 2 } (.exhausted "vectors")
  refuse good { limits with pieces := 1 } (.exhausted "pieces")
  refuse bad { limits with bytes := 1 } (.exhausted "bytes")
  let stuck ← load (← fixture "stuck.spock") "stuck"
  refuse stuck limits .continuation

structure Whole where
  graph : Surface.Graph
  model : String
  ctx : BehaviorContext
  closed : Tree × List V

def whole (g : Surface.Graph) (m : String) : IO Whole := do
  let .ok c := readB g m | throw (IO.userError s!"readB failed {m}")
  return ⟨g, m, c, ← cover c.fair.whole⟩

def visit : Occurrence := ⟨2,0⟩

-- The checker receives precisely the proposed cover. Never fill in a
-- missing view from the input that was used to drive search.
def checkB (i : Whole) (k : Occurrence) (e : Candidate) (t? : Option Tree) : Bool :=
  match rd : readB i.graph i.model with
  | .error _ => false
  | .ok c =>
    let b : BoundB i.graph i.model c.program.scope c := ⟨rd, rfl⟩
    match e, t? with
    | .inl _, none => false
    | .inl p, some t =>
      if f : c.refined.steps.context.constraints.isEmpty = true then
      if g : c.refined.steps.properties.isEmpty = true then
      if a : c.program.starts.all t.has = true then
      if d : clean c.program t t = true then
      if o : opensAll c.fair.whole = true then
      if r : t.every (goodR c.fair.whole t) = true then
      if h : provesB c.temporal k t (.whole p) = true then
        let free := And.intro (List.isEmpty_iff.mp f) (List.isEmpty_iff.mp g)
        let prior := (closedB b free a d o r).1
        let _proof := propertyB b prior a d h
        true
      else false else false else false else false else false else false else false
    | .inr l, none =>
      if h : brokenT c.temporal k l = true then
      if nv : c.model.views = [] then
        let _proof := violationB b (seesB_plain nv) h
        true
      else false else false
    | .inr l, some t =>
      if c.model.views.isEmpty then false else
      if h : brokenT c.temporal k l = true then
      if a : c.program.starts.all t.has = true then
      if d : clean c.program t t = true then
      if s : c.sees t = true then
        let _proof := violationB b (seesB a d s) h
        true
      else false else false else false else false

def expectB (i : Whole) (line : String) (k : Occurrence) (holds : Bool) :
    IO (Candidate × Option Tree) := do
  match behavior limits i.ctx i.closed with
  | .error why => throw (IO.userError s!"{i.model} refused {repr why}")
  | .ok (e, t) =>
    unless checkB i k e t do throw (IO.userError s!"{i.model} failed independent replay")
    probe s!"{line} {i.model} checked holds" holds e.isLeft
    return (e, t)

def refuseB (i : Whole) (want : Stop) : IO Unit := do
  match behavior limits i.ctx i.closed with
  | .ok (e, t) => throw (IO.userError s!"{i.model} expected refusal, checked={checkB i visit e t}")
  | .error got =>
    let detail := s!"{i.graph.entry} {i.model} expected={repr want} actual={repr got}"
    unless got = want do throw (IO.userError s!"FAIL {detail}")
    IO.println s!"PASS {detail}"

def expanded (linear : Surface.Graph) : IO Unit := do
  let _ ← expectB (← whole linear "exchanges_ok") "linear:39" slot true
  let (.inr l, none) ← expectB (← whole linear "exchanges_bad") "linear:40" slot false
    | throw (IO.userError "expected plain refutation")
  probe "exchanges_bad [0,2] return 0" true (decide (l = jump))
  let g ← fixture "bound.spock"
  let both ← whole g "bound_ok"
  let _ ← expectB both "bound:10" slot true
  probe "bound:13 both expanded binder values" true
    (decide (both.ctx.model.expansion.instances.map (·.values) = [[.int 1], [.int 2]]))
  let (.inr l, none) ← expectB (← whole g "bound_bad") "bound:16" slot false
    | throw (IO.userError "expected one-duty refutation")
  probe "one-duty loop against both duties" false (checkB both slot (.inr l) none)

def fairness (g : Surface.Graph) : IO Unit := do
  let weak ← whole g "scheduled_ok"
  let _ ← expectB weak "schedule:34" visit true
  let (.inr wait, none) ← expectB (← whole g "scheduled_bad") "schedule:29" visit false
    | throw (IO.userError "expected waiting loop")
  probe "waiting without weak fairness" false (checkB weak visit (.inr wait) none)
  let strong ← whole g "strong_ok"
  let _ ← expectB strong "schedule:15" visit true
  let _ ← expectB (← whole g "base") "schedule:11" visit false
  let _ ← expectB (← whole g "strong_bad") "schedule:16" visit false
  let next ← whole (← fixture "next.spock") "only_next"
  let (.inr bypass, none) ← expectB next "next:35" visit false
    | throw (IO.userError "expected bypass loop")
  probe "bypass without strong enter" false (checkB strong visit (.inr bypass) none)

def views (g : Surface.Graph) : IO Unit := do
  let _ ← expectB (← whole g "changes_ok") "schedule:19" visit true
  let i ← whole g "changes_bad"
  let (.inr l, some t) ← expectB i "schedule:23" visit false
    | throw (IO.userError "expected viewed refutation with tree")
  probe "changes_bad [0,2] return 0, three states, two duties, second viewed" true
    (decide (l = jump) && t.count == 3 && t.has (v 1) &&
     i.ctx.model.expansion.instances.length == 2 && decide (i.ctx.model.views = [⟨3,1⟩]))
  probe "removed view tree" false (checkB i visit (.inr l) none)
  let short := build l.states
  probe "loop-only view tree" false (checkB i visit (.inr l) (some short))
  refuseB { i with closed := (.leaf, i.closed.2) } .missingView
  refuseB { i with closed := (short, l.states) } .cover
  for (file, why) in [("fault.spock", Stop.fault), ("gap.spock", Stop.gap)] do
    let j ← whole (← fixture file) "changes_bad"
    let answers := j.ctx.model.expansion.fairness.answered
    probe s!"{file}:25 only off-loop view fails" true
      (brokenT j.ctx.temporal visit l && answers (v 0) && !answers (v 1) && answers (v 2) &&
       !checkB j visit (.inr l) (some t))
    refuseB j why

end F0.V11.Compiled.ProductFeed.Controls

open F0.V11.Compiled.ProductFeed.Controls in
def main : IO Unit := do
  let g ← fixture "linear.spock"
  checkpoint g
  limitsT g
  expanded g
  let schedule ← fixture "schedule.spock"
  fairness schedule
  views schedule
