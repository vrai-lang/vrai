import Std.Data.TreeSet
import NumberCount
import SymHint

/-!
# Writing a certificate for every number

Untrusted. The kernel checks what this writes, as it does for `SymHint`, whose search does the work. The state it is given is a
pair of the number and a state of the source, with the number as the first cell.

The invariant is the list that the author calls `inductive` in the source, or the declared invariants if there is none. A range in the
state type is one more. If that is not enough, what `init` requires of its choices is tried too (`guards.py` of `v11_sym/auto`), as a suggestion:
it is proved like the rest, takes the place of nothing that is declared, and the certificate lists it as derived from `init`.
There is one policy, `options`, and nothing here looks at a name.

A model with step properties, or with a type that ends at the number, gets the certificate that `safe_for` takes.

If the invariant is not enough, a loss is looked for: a trace that fails for every number of the domain. It is found
at one number, by breadth first search and symbolic replay, and then followed on the whole domain.
-/

namespace F0.V11.Number.Make
open Lean Surface
open F0.V11.Sym F0.V11.Sym.Make
open SourceSem (Failure)
open NumberStatementV11

/-- The one policy. Induction uses a single integer term with bounds. -/
def options : Make.Options :=
  { cap := 128, span := 1, single := 0, drawn := 1, sets := 1, seq := 8, marks := 128, guards := 256, own := 4096, limit := 4000,
    piece := 1000 }

/-- The greatest number for which a search lists the states of a model that chooses from a range. -/
def listed : Int := 4096

/-- Whether an action chooses from a range that is not known. -/
partial def draws : Act → Bool
  | .any (.lit _) a => draws a
  | .any _ _ => true
  | .require _ a | .let_ _ a => draws a
  | .ite _ a b | .bind a b => draws a || draws b
  | .arms bs => bs.any draws
  | .match_ _ _ arms => arms.any fun (_, _, a) => draws a
  | _ => false

/-- A bound that is the marker is the number, which cell 0 is. -/
def atNumber (a : Atom) : Atom :=
  if a.k == marker then ⟨0, (1, 0) :: a.ts⟩
  else if a.k == -marker then ⟨0, (-1, 0) :: a.ts⟩
  -- A half-open upper bound gives the fact x + 1 - n ≤ 0.
  else if a.k == 1 - marker then ⟨1, (-1, 0) :: a.ts⟩
  else a

/-- The elements of a list of the source. -/
def elementsOf_ : Surface.Expr → List Surface.Expr
  | .mk (.seq xs) _ => xs
  | _ => []

/-- What a model sets `invariants` to. -/
def invariantsOf (g : Graph) (m : String) : Except String (List Surface.Expr) := do
  let (_, _, _, es) ← canonical g m
  pure ((es.findSome? fun
    | .set k e _ => if k.text == "invariants" then some (elementsOf_ e) else none
    | _ => none).getD [])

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

/-- Before sampling init, check whether its first required call can ever reach its
equality base case. With checked addition or subtraction, successful recursive
arguments are exactly start + k * stride until the function returns or faults.
No conclusion about the model follows from declining this sample. -/
private def missedBase (p : Prog) (init : Nat) : Option (Int × Int × Int) := do
  let some action := nth p.acts init | none
  let first ← match action with
    | .any e _ | .let_ e _ | .ret e | .require e _ | .ite e _ _ => some e
    | _ => none
  let .call f [.lit (.int start)] := first | none
  let some (.ite (.op op args) yes no) := nth p.funcs f | none
  let target ← match args with
    | [.var 0, .lit (.int z)] | [.lit (.int z), .var 0] => some z
    | _ => none
  let branch ← match op with
    | .eq => some no
    | .ne => some yes
    | _ => none
  -- Only a direct call or the demanded value of a let, never a conditional use.
  let call := match branch with | .let_ e _ => e | e => e
  let .call g [arg] := call | none
  guard (f == g)
  let stride ← match arg with
    | .op (.arith .add _ _) [.var 0, .lit (.int k)] => some k
    | .op (.arith .sub _ _) [.var 0, .lit (.int k)] => some (-k)
    | .var 0 => some 0
    | _ => none
  let distance := target - start
  guard (distance != 0 && (stride == 0 || distance * stride < 0 || distance % stride != 0))
  return (start, stride, target)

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

/-- Recover terms only for the concrete path to a failure. At each step use the
first term with the requested value, as in breadth-first insertion order. -/
private def termsAt (l : Lifted) (dom : Cube) (n : Int) (starts : List Sv) (path : List V) :
    Option (List Sv) := do
  let c := l.wrapped
  let mut tr := []
  for v in path.reverse do
    let ss ← match tr with
      | [] => pure starts
      | s :: _ => Prod.fst <$> stepsNear c n dom [numbered_ s] (.call c.base.next [.var 0])
    let s ← ss.findSome? fun t => do
      let s ← bare t
      guard ((s.inst fun _ => .int n).same v)
      return s
    tr := s :: tr
  return tr

/-- Search the concrete successors already returned by `look`. Only a path that
also replays symbolically can become a candidate for the whole interval. -/
def traceAt (l : Lifted) (dom : Cube) (n : Int) (p : Program) : Option (List Sv × Failure) := do
  let (starts, _) ← stepsNear l.wrapped n dom [.cell 0] (.call l.start [.var 0])
  let mut seen : Std.TreeSet V V.cmp := ∅
  let mut row := #[]
  for s in starts do
    let v := (← bare s).inst fun _ => .int n
    unless seen.contains v do
      seen := seen.insert v
      row := row.push [v]
  let mut count := 0
  while !row.isEmpty do
    let mut next := #[]
    for tr in row do
      let v ← tr.head?
      count := count + 1
      if count > most then failure
      let .ok (ws, f) := p.look v | failure
      if let some f := f then return (← termsAt l dom n starts tr, f)
      for w in ws do
        unless seen.contains w do
          seen := seen.insert w
          next := next.push (w :: tr)
    row := next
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

/-- Where the truth of an unanswered comparison with the input changes.
The number is the only cell on a path through init. -/
private def cutAt : Want → Option Int
  | .ask ⟨k, [(a, 0)]⟩ =>
    if a > 0 then some ((-k) / a)
    else if a < 0 then some ((k - 1) / (-a))
    else none
  | _ => none

/-- Explain a stalled first map choice without materializing its value range.
Follow only unconditional bindings. A range in a let may supply the values,
but the keys must be known independently of it. -/
private def mapRange (p : Prog) (c : Cube) : Nat → List Sv → Act → Option (Nat × Atom × Atom)
  | m + 1, env, .let_ e a => do
    match sev p c m env e with
    | .ok v => mapRange p c m (v :: env) a
    | .need _ =>
      let .any (.op .maps [keys, .var 0]) _ := a | none
      let ks ← match keys with
        | .var (i + 1) => (nth env i).bind (Sym.values c)
        | .lit (.list ks) => some ks
        | _ => none
      return (ks.length, ← rangeOf p c m env e)
    | .fault => none
  | m + 2, env, .any (.op .maps [keys, vals]) _ => do
    let .ok k := sev p c m env keys | none
    let ks ← Sym.values c k
    return (ks.length, ← rangeOf p c m env vals)
  | _, _, _ => none

private def mapGap (l : Lifted) (lo hi : Int) : Option String := do
  let a ← nth l.base.prog.acts l.init
  let (keys, x, y) ← mapRange l.base.prog (domain lo hi) budget [.cell 0] a
  for n in [lo, hi] do
    let ρ := fun (_ : Nat) => V.int n
    let size := (y.eval ρ - x.eval ρ + 1).toNat
    if size ^ keys > mostMaps then
      return s!"init at {n}: {size} values for {keys} keys exceed the map set budget of {mostMaps}"
  none

/-- If an operation needs the value itself, try the finite cell view on
a small span. Only a request to split that cell justifies singleton pieces.
This probe writes no evidence: each piece has to pass startCheck. -/
private def needsValue (find : Cube → IO (Option (List Pick))) (wants : IO.Ref (List Want))
    (lo hi : Int) : IO Bool := do
  if lo ≥ hi || hi > listed || (hi - lo + 1).toNat > spanMost then return false
  let vs := (intsFrom lo (hi - lo + 1).toNat).map V.int
  let _ ← find { domain lo hi with doms := [.fin vs] }
  return (← wants.get).any fun | .split 0 => true | _ => false

/-- First try one witness. If that fails, separate the cases asked for by the
initial search. All pieces share the path budget and induction hypothesis. -/
private def initial (j : Job) (l : Lifted) (lo hi : Int) : IO (List StartPiece) := do
  let left ← IO.mkRef 100000
  let wants ← IO.mkRef []
  let act := Act.call l.start [.var 0]
  let find := fun c => path j.c.base.prog c wants left (fun _ => .ok true) [] budget [.cell 0] act true
  let pick ← find (startDomain lo hi)
  let questions ← wants.get
  let cuts ← if pick.isSome then pure []
    else if questions.any (fun | .stuck => true | _ => false) && (← needsValue find wants lo hi) then
      pure (intsFrom lo (hi - lo).toNat)
    else pure ((questions.filterMap cutAt).filter (fun k => lo ≤ k && k < hi))
  let mut first := lo
  let mut out := []
  for last in cuts.eraseDups.mergeSort (· ≤ ·) ++ [hi] do
    let c := startDomain first last
    let some ps ← (if cuts.isEmpty then pure pick else find c)
      | throw (.userError ((mapGap l first last).getD s!"init has no path for {first}..{last} in the {j.phase} obligation"))
    let run ← (acting entering ⟨c, []⟩ [] budget [.cell 0] act).run j
    let (cert, subs, _) := inPieces Land.weight options.piece run
    out := (last, ps, cert, subs) :: out
    first := last + 1
  return out.reverse

/-- `<graph> <model> <constant> <lo> <hi> <out>` writes a certificate of safety, or of a loss if there is none. With `<graph> <model>` once
more, the invariants of that model are what `init` requires, and they are tried if the declared ones are not enough. -/
def main (args : List String) : IO UInt32 := do
  let graph :: model :: x :: lo :: hi :: out :: suggested := args
    | throw (.userError "usage: graph model constant lo hi out [graph model]")
  let (some lo, some hi) := (lo.toInt?, hi.toInt?) | throw (.userError "the domain is two integers")
  unless domainOk lo hi do throw (.userError s!"no literal can be each number from {lo} to {hi}")
  let g ← readGraph graph
  let some o := ownerOf g model x | throw (.userError s!"model {model} gives {x} no value, or its name is in two files")
  let [.mk _ place] := values g o x | throw (.userError s!"model {o} gives {x} more than one value")
  let g := withNumber g o x marker
  let proposal := liftedOf g model x
  -- A marker outside the requested interval says nothing about the count reader.
  -- Inside it, both routes require readC to load this exact graph. Confirm the
  -- gap on readC itself before advising the driver against a second attempt.
  if let .error reason := proposal then
    if lo ≤ marker && marker ≤ hi && reason.endsWith ": binder budget" then
      if let .error (.gap (.frame "binder budget")) := readC g model then
        IO.eprintln s!"reader: binder budget at {x}={marker} within {lo}..{hi}"
        return 4
  let (l, t, properties) ← ofExcept proposal
  let named ← ofExcept (inductiveOf g model)
  let q := ← ofExcept (do (← partsOf g model named).lifted x)
  let steps := !properties.isEmpty || l.types.isSome
  let judged : Judged := ⟨t.judging, ⟨0, []⟩, [], t.overPairs properties, 0⟩
  let some p := l.at lo | throw (.userError "the program has another shape for other numbers")
  let c := l.wrapped
  let dom := domain lo hi
  let begin_ ← IO.monoMsNow
  unless l.assumed lo hi do throw (.userError "an assumption does not hold on the whole domain")
  if let some (start, stride, target) := missedBase p.prog l.init then
    throw (.userError s!"init at {x}={lo}: recursion from {start} by {stride} cannot reach base {target}")
  -- One state gives the shape of all.
  let (_, v) ← firstStart ⟨p, []⟩ l.init true
  let (shape, sk) ← ofExcept do
    let (env, t) ← stateType g model
    (do let n ← newCell .int x fun i => [⟨lo, [(-1, i)]⟩, ⟨-hi, [(1, i)]⟩]
        pure (Sv.con 0 [n, ← skeleton env options.cap options.span options.seq options.ints t v "s"])
      : StateT Skeleton (Except String) Sv).run { single := options.single }
  let sk := { sk with facts := sk.facts.map atNumber }
  let failed ← IO.mkRef none
  let start_ := fun (labels : List String) (phase : String) (h : Hint) (divided : IO.Ref (Option (Int × Atom))) => do
    pure { c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
           known := ← IO.mkRef (Array.replicate h.preds.length none), limit := options.limit
           guards := options.guards, fresh := options.fresh, drawn := options.drawn > 0, named := sk.fixed.toList, log := false
           piece := options.piece, judged := if steps then some judged else none, pin := options.pin, phase, failed, sets := options.sets > 0, own := options.own
           divided : Job }
  -- The driver writes other numbers at this place of the source, for the engine.
  let origin : List (String × Json) := [("owner", o), ("place", enc [place.lo, place.hi])]
  let write := fun (parts : List (String × Json)) => IO.FS.writeFile out ((Json.mkObj (origin ++ parts)).compress ++ "\n")
  let prepare := fun (q : Lifted) => hintOf c.base q.wrapped.base shape sk options.marks
  let safe := fun (h : Hint) (labels : List String) (derived : List Json) => show IO Unit from do
    let h := if steps then { h with steps := t.judging.prog } else h
    let start_ := start_ labels
    let first ← start_ "start" h (← IO.mkRef none)
    let start ← initial first l lo hi
    let mut h := h
    let mut result := none
    while result.isNone do
      let divided ← IO.mkRef none
      try
        let second ← start_ "step" h divided
        let y := source c h
        if let some m ← (dead y).run second then throw (.userError s!"the invariant holds nowhere: {(enc m).compress}")
        -- These obligations depend only on the source state. A missing range
        -- or deadlock proof can rule out this hint before expanding every step.
        let own ← (owning y).run { second with phase := "own" }
        let run ← (acting entering y [] (stepFuel c) [h.shape] (stepAct c)).run second
        let edges ← if !steps then pure none else
          try some <$> (acting judging y [] (budget + 1) [h.shape] (paired c.base.next)).run { second with phase := "edges" }
          catch e =>
            -- The claim for a type that ends at the number has the step properties in it. Any other can leave them out.
            if l.types.isSome then throw e
            IO.println s!"the step properties are left out: {e}"
            pure none
        result := some (second, run, own, edges)
      catch e =>
        let some q ← divided.get | throw e
        h := { h with quots := h.quots ++ [q] }
    let some (second, run, own, edges) := result | throw (.userError "no step")
    let judged_ : List (String × Json) ← match edges with
      | none => pure []
      | some run => do
        -- The table has an `init` of its own.
        let third := { ← start_ "table" anything (← IO.mkRef none) with c := t.wrapped }
        let table ← initial third t lo hi
        let (run, subs, _) := inPieces Keep.weight options.piece run
        pure [("table", enc table), ("edges", enc (⟨run, subs⟩ : EdgeCert))]
    h := { h with steps := ⟨[], [], []⟩ }
    let frames := (← second.frames.get).toList
    let (run, subs, stepParts) := inPieces Land.weight options.piece run
    let (own, ownSubs, ownParts) := inPieces Own.weight options.piece (.arms (own.map ownCases))
    let framed := fun (rs : List Frame) => bunches options.piece (rs.map fun r => Case.weight (fun _ => 3) r.tree)
    let startFrames := (← first.frames.get).toList
    let whole : List (String × Json) := [("outcome", "safe"), ("derived", .arr derived.toArray), ("hint", enc h), ("startFrames", enc startFrames), ("startFrameParts", enc (framed startFrames)),
      ("frameParts", enc (framed frames)), ("start", enc start),
      ("step", enc (⟨frames, run, subs, own, ownSubs⟩ : StepCert)), ("stepParts", enc stepParts), ("ownParts", enc ownParts)]
    write (judged_ ++ whole)
    IO.println s!"safe\t{(← IO.monoMsNow) - begin_} ms\tcells {h.cube.doms.length}\tpredicates {h.preds.length}"
  let why := fun (h : Hint) (labels : List String) (places : List (Nat × Nat)) => do
    if let some (branch, x) ← failed.get then
      let j ← start_ labels (((branch.getObjValAs? String "phase").toOption).getD "step") h (← IO.mkRef none)
      IO.FS.writeFile (out ++ ".failure") ((← report j places branch x).pretty ++ "\n")
  let (h, labels, places) := prepare q
  try safe h labels []; return 0
  catch e =>
    IO.println s!"no proof of safety: {e}"
    why h labels places
  if let [graph, more] := suggested then
    let added : IO (Lifted × List Json) := do
      let g := withNumber (← readGraph graph) o x marker
      let own := match named with
        | some e => elementsOf_ e
        | none => (invariantsOf g model).toOption.getD []
      let guards ← ofExcept (invariantsOf g more)
      let q := ← ofExcept (do (← partsOf g model (some (.mk (.seq (own ++ guards)) place))).lifted x)
      return (q, guards.map fun
        | .mk (.path p) _ => Json.str ("::".intercalate (p.segments.map (·.text)))
        | _ => .null)
    match ← added.toBaseIO with
    | .error e => IO.println s!"what init requires is no invariant here: {e}"
    | .ok (q, guards) =>
      failed.set none
      let (h, labels, places) := prepare q
      try safe h labels guards; return 0
      catch e =>
        IO.println s!"nor with what init requires: {e}"
        why h labels places
  if l.types.isSome then
    IO.println "a loss is not looked for: a type ends at the number"
    return 3
  -- A loss, found at one number and then followed at all.
  for n in [lo, (lo + hi) / 2, hi].eraseDups do
    if n > listed && l.base.prog.acts.any draws then continue
    let some p := l.at n | continue
    let some (tr, f) := traceAt l dom n p | continue
    let j ← start_ labels "loss" h (← IO.mkRef none)
    if let some t ← (casesUpTo options.limit (asksOf l f tr) ⟨dom, []⟩).run j then
      write [("outcome", "violation"), ("trace", enc tr), ("failure", failureJson f), ("cases", enc t), ("length", tr.length)]
      IO.println s!"loss\t{(← IO.monoMsNow) - begin_} ms\tstates {tr.length}"
      return 0
    -- A failure at one number is diagnostic only. The certificate needs the same trace for every number.
    let kind := match f with
      | .stepFault => "step fault"
      | .predicateFault i => s!"fault in predicate {i}"
      | .predicateFalse i => s!"false predicate {i}"
      | .deadlock => "deadlock"
    IO.println s!"candidate {kind} at {x} = {n} was not established for the whole domain: {(enc tr).compress}"
  IO.println "open"
  return 3

end F0.V11.Number.Make
