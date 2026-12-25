import NumberRead
import SymHint

/-!
# Writing a certificate for every number

Untrusted. The kernel checks what this writes, as it does for `SymHint`, whose search does the work. The state it is given is a
pair of the number and a state of the source, with the number as the first cell.

The invariant is the list that the author calls `inductive` in the source, or the declared invariants if there is none.
There is one policy, `options`, and nothing here looks at a name.

If the invariant is not enough, a loss is looked for: a trace that fails for every number of the domain. It is found
at one number, by breadth first search over terms, and then followed on the whole domain.
-/

namespace F0.V11.Number.Make
open Lean Surface
open F0.V11.Sym F0.V11.Sym.Make
open SourceSem (Failure)
open NumberStatementV11

/-- The one policy. Numbers are terms with bounds and never listed. -/
def options : Make.Options :=
  { cap := 128, span := 1, single := 0, drawn := 1, sets := 1, seq := 8, marks := 128, guards := 256, own := 4096, limit := 4000,
    piece := 1000 }

/-- States of the search for a loss. -/
def most : Nat := 4000

def failureJson : Failure → Json
  | .stepFault => at_ 0 []
  | .predicateFault i => at_ 1 [enc i]
  | .predicateFalse i => at_ 2 [enc i]
  | .deadlock => at_ 3 []

def ofExcept {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (.userError e)

/-- The case of each question that holds of this number. -/
def Cube.refine (c : Cube) (n : Int) (w : Want) : Option Cube := match w with
  | .ask a => some (c.know (if decide (a.eval (fun _ => .int n) ≤ 0) then a else a.neg))
  | _ => none

/-- What a step from this state is, near the number `n`. -/
partial def stepsNear (c : Context) (n : Int) (x : Cube) (env : List Sv) (a : Act) (left : Nat := 64) :
    Option (List Sv × Bool) := match left, (sinterp c.base.prog x budget).rn env a with
  | _, .done ss f => some (ss, f)
  | 0, _ => none
  | left + 1, .need w => (Cube.refine x n w).bind fun y => stepsNear c n y env a left

def bare : Sv → Option Sv
  | .con 0 [_, s] => some s
  | .val (.con 0 [_, v]) => some (.val v)
  | _ => none

/-- A trace to a first failure at the number `n`, as terms over the number. -/
def traceAt (l : Lifted) (dom : Cube) (n : Int) (p : Program) : Option (List Sv × Failure) := do
  let c := l.wrapped
  let key := fun (s : Sv) => (enc (s.inst fun _ => .int n)).compress
  let (starts, _) ← stepsNear c n dom [.cell 0] (.call l.start [.var 0])
  let mut seen : Std.HashSet String := {}
  let mut row : List (List Sv) := []
  for s in starts do
    let s ← bare s
    if !seen.contains (key s) then
      seen := seen.insert (key s)
      row := row ++ [[s]]
  let mut count := 0
  while !row.isEmpty do
    let mut next : Array (List Sv) := #[]
    for tr in row do
      let s ← tr.head?
      count := count + 1
      if count > most then failure
      let .ok (_, f) := p.look (s.inst fun _ => .int n) | failure
      if let some f := f then return (tr, f)
      let (ss, _) ← stepsNear c n dom [numbered_ s] (.call c.base.next [.var 0])
      for t in ss do
        let t ← bare t
        if !seen.contains (key t) then
          seen := seen.insert (key t)
          next := next.push (t :: tr)
    row := next.toList
  failure

/-- What `traced` decides, with the question that keeps it from an answer. -/
def asksOf (l : Lifted) (f : Failure) (tr : List Sv) (c : Cube) : Sx Bool := Id.run do
  let p := l.wrapped.base
  if traced l c f tr then return .ok true
  let run := fun (env : List Sv) (a : Act) => match (sinterp p.prog c budget).rn env a with
    | .need w => some w
    | _ => none
  if let some w := run [.cell 0] (.call l.start [.var 0]) then return .need w
  for s in tr.reverse do
    let s := numbered_ s
    if let some w := run [s] (.call p.next [.var 0]) then return .need w
    for f in p.invariants do
      if let .need w := (sev p.prog c budget [.val (.list []), s] (.call f [.var 1])).bind (Sv.truth c) then return .need w
    if p.bounded then
      if let .need w := sWithin p.prog.defs c typeDepth p.state s then return .need w
  return .ok false

/-- The engine's trace at each of these numbers, in `at_<n>.json`, is the one that a claim has there. -/
def replayed (graph model : String) (tr : List Sv) (ns : List Int) : IO Unit := do
  let g ← readGraph graph
  let show_ := fun (vs : List V) => vs.map (·.toJson.compress)
  for n in ns do
    let seen ← engineTrace g model s!"at_{n}.json"
    unless show_ seen == show_ (statesAt tr n) do
      throw (.userError s!"the engine has another trace at {n}: {show_ seen}, and not {show_ (statesAt tr n)}")

/-- `<graph> <model> <constant> <lo> <hi> <out>` writes a certificate of safety, or of a loss if there is none. -/
def main (args : List String) : IO UInt32 := do
  let [graph, model, x, lo, hi, out] := args | throw (.userError "usage: graph model constant lo hi out")
  let (some lo, some hi) := (lo.toInt?, hi.toInt?) | throw (.userError "the domain is two integers")
  unless domainOk lo hi do throw (.userError s!"no literal can be each number from {lo} to {hi}")
  let g ← readGraph graph
  let some o := ownerOf g model x | throw (.userError s!"model {model} gives {x} no value, or its name is in two files")
  let [.mk _ place] := values g o x | throw (.userError s!"model {o} gives {x} more than one value")
  let g := withNumber g o x marker
  let l := ← ofExcept (do (← partsOf g model).lifted x)
  let named ← ofExcept (inductiveOf g model)
  let q := ← ofExcept (do (← partsOf g model named).lifted x)
  let some p := l.at lo | throw (.userError "the program has another shape for other numbers")
  let c := l.wrapped
  let dom := domain lo hi
  let begin_ ← IO.monoMsNow
  unless l.assumed lo hi do throw (.userError "an assumption does not hold on the whole domain")
  -- One state gives the shape of all.
  let (_, v) ← firstStart ⟨p, []⟩ l.init true
  let (shape, sk) ← ofExcept do
    let (env, t) ← stateType g model
    (do let n ← newCell .int x fun i => [⟨lo, [(-1, i)]⟩, ⟨-hi, [(1, i)]⟩]
        pure (Sv.con 0 [n, ← skeleton env options.cap options.span options.seq options.ints t v "s"])
      : StateT Skeleton (Except String) Sv).run { single := options.single }
  let (h, labels, places) := hintOf c.base q.wrapped.base shape sk options.marks
  let failed ← IO.mkRef none
  let start_ := fun (phase : String) (h : Hint) (divided : IO.Ref (Option (Int × Atom))) => do
    pure { c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
           known := ← IO.mkRef (Array.replicate h.preds.length none), limit := options.limit
           guards := options.guards, fresh := options.fresh, drawn := options.drawn > 0, named := sk.fixed.toList, log := false
           piece := options.piece, judged := none, pin := options.pin, phase, failed, sets := options.sets > 0, own := options.own
           divided : Job }
  -- The driver writes other numbers at this place of the source, for the engine.
  let origin : List (String × Json) := [("owner", o), ("place", enc [place.lo, place.hi])]
  let write := fun (parts : List (String × Json)) => IO.FS.writeFile out ((Json.mkObj (origin ++ parts)).compress ++ "\n")
  let safe := fun (_ : Unit) => show IO Unit from do
    let some pick ← path c.base.prog dom (← IO.mkRef []) (← IO.mkRef 100000) (fun _ => .ok true) [] budget [.cell 0]
      (.call l.start [.var 0]) true | throw (.userError "init has no path that is one for the whole domain")
    let first ← start_ "start" h (← IO.mkRef none)
    let start ← (acting entering ⟨dom, []⟩ [] budget [.cell 0] (.call l.start [.var 0])).run first
    let mut h := h
    let mut result := none
    while result.isNone do
      let divided ← IO.mkRef none
      try
        let second ← start_ "step" h divided
        let y := source c h
        if let some m ← (dead y).run second then throw (.userError s!"the invariant holds nowhere: {(enc m).compress}")
        let run ← (acting entering y [] (stepFuel c) [h.shape] (stepAct c)).run second
        let own ← (owning y).run { second with phase := "own" }
        result := some (second, run, own)
      catch e =>
        let some q ← divided.get | throw e
        h := { h with quots := h.quots ++ [q] }
    let some (second, run, own) := result | throw (.userError "no step")
    let frames := (← second.frames.get).toList
    let (run, subs, stepParts) := inPieces Land.weight options.piece run
    let (own, ownSubs, ownParts) := inPieces Own.weight options.piece (.arms (own.map ownCases))
    let (start, startSubs, startParts) := inPieces Land.weight options.piece start
    let framed := fun (rs : List Frame) => bunches options.piece (rs.map fun r => Case.weight (fun _ => 3) r.tree)
    let startFrames := (← first.frames.get).toList
    write [("outcome", "safe"), ("hint", enc h), ("startFrames", enc startFrames), ("startFrameParts", enc (framed startFrames)),
      ("frameParts", enc (framed frames)), ("start", enc start), ("startSubs", enc startSubs), ("startParts", enc startParts),
      ("pick", enc pick), ("step", enc (⟨frames, run, subs, own, ownSubs⟩ : StepCert)), ("stepParts", enc stepParts), ("ownParts", enc ownParts)]
    IO.println s!"safe\t{(← IO.monoMsNow) - begin_} ms\tcells {h.cube.doms.length}\tpredicates {h.preds.length}"
  try safe (); return 0
  catch e =>
    IO.println s!"no proof of safety: {e}"
    if let some (branch, x) ← failed.get then
      let j ← start_ (((branch.getObjValAs? String "phase").toOption).getD "step") h (← IO.mkRef none)
      IO.FS.writeFile (out ++ ".failure") ((← report j places branch x).pretty ++ "\n")
  -- A loss, found at one number and then followed at all.
  for n in [lo, (lo + hi) / 2, hi].eraseDups do
    let some p := l.at n | continue
    let some (tr, f) := traceAt l dom n p | continue
    let j ← start_ "loss" h (← IO.mkRef none)
    if let some t ← (casesUpTo options.limit (asksOf l f tr) ⟨dom, []⟩).run j then
      write [("outcome", "violation"), ("trace", enc tr), ("failure", failureJson f), ("cases", enc t), ("length", tr.length)]
      IO.println s!"loss\t{(← IO.monoMsNow) - begin_} ms\tstates {tr.length}"
      return 0
    IO.println s!"the trace of {n} is not one for the whole domain: {(enc tr).compress}"
  IO.println "open"
  return 3

end F0.V11.Number.Make
