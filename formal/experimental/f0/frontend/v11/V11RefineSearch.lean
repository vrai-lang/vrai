import V11Search
import V11RefineCert

/-!
# Untrusted search with refinement maps

Explores a model breadth first in the order of the Rust engine, and proposes a state set or a trace.
Nothing here is imported by a proof: `auditRoot` rejects a root that depends on it.
-/

namespace F0.V11.Search
open SourceSem (Failure Gap Res)

inductive FoundR where
  | closed (states : List V)
  /-- Traces are last state first. -/
  | state (trace : List V) (failure : Failure)
  | property (trace : List V) (failure : StepFailure)
  | refinement (trace : List V) (failure : RefineFailure)
  /-- The constraints exclude a state that breaks an invariant. -/
  | hidden (trace : List V)
  | gap (why : String)
  | large (seen : Nat)

instance : Inhabited FoundR := ⟨.large 0⟩

/-- An answer, or why there is none. -/
def answer {α} (what : String) : Res α → Except FoundR α
  | .ok a => .ok a
  | .fault => .error (.gap s!"{what} faults")
  | .gap g => .error (.gap (gapText g))

/-- The new states among the targets. Each is judged as the engine does: the constraints, the invariants,
the step properties, and then the requests. -/
def siftR (c : RefineContext) (from_ : Option V) (seen : Seen) (next : List V) :
    List V → Except FoundR (List V × Seen)
  | [] => .ok (next, seen)
  | w :: ws => do
    let trace := w :: (from_.map (traceOf seen)).getD []
    let base := c.steps.context.base
    let inside ← answer "constraint" (c.steps.context.lets from_ w)
    unless base.sound w do
      unless inside do throw (.hidden trace)
      if let some f ← answer "look" (base.diagnostic w) then throw (.state trace f)
    match from_ with
    | none =>
      if let some k ← answer "refinement" (c.opens w) then throw (.refinement trace (.start k))
    | some v =>
      if let some f ← answer "property" (c.steps.judge ⟨v, w⟩) then throw (.property trace f)
      if let some k ← answer "refinement" (c.moves ⟨v, w⟩) then throw (.refinement trace (.step k))
    if !inside || seen.contains w then siftR c from_ seen next ws
    else siftR c from_ (seen.insert w from_) (w :: next) ws

partial def bfsR (c : RefineContext) (limit : Nat) : List V → List V → Seen → FoundR
  | [], [], seen => .closed seen.keys
  | [], next, seen => bfsR c limit next.reverse [] seen
  | v :: rest, next, seen =>
    if seen.size > limit then .large seen.size else
    match c.steps.context.base.look v with
    | .gap g => .gap (gapText g)
    | .fault => .gap "look"
    | .ok (_, some f) => .state (traceOf seen v) f
    | .ok (ws, none) => match siftR c (some v) seen next ws with
      | .ok (next, seen) => bfsR c limit rest next seen
      | .error found => found

def exploreR (c : RefineContext) (limit : Nat) : FoundR :=
  match siftR c none ∅ [] c.steps.context.base.starts with
  | .ok ([], _) => .gap "no start satisfies the constraints"
  | .ok (next, seen) => bfsR c limit next.reverse [] seen
  | .error found => found

def occurrenceText (k : Occurrence) : String := s!"{k.position}.{k.index}"

def standingText : Standing → String
  | .selected => "selected"
  | .fair => "fair"
  | .unsupported g => s!"unsupported ({gapText g})"
  | .unasked => "unasked"

/-- `search <graph> <model> <limit> <certificate>` prints the requests with their standings, and then one
tab-separated line with the result. The certificate has a closed set, or a trace, last state first. It exits
with 0 only if it wrote one. -/
def mainR (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readR (← graphFile graph) model .finite with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.standings do IO.println s!"request\t{occurrenceText k}\t{standingText s}"
  let write := fun (vs : List V) (f : Option Failure) =>
    IO.FS.writeFile out ((Certificate.mk model f vs).toJson.compress ++ "\n")
  match exploreR c limit.toNat! with
  | .closed vs => write vs none; IO.println s!"safe\t{vs.length}"; return 0
  | .state tr f => write tr (some f); IO.println s!"state\t{tr.length}"; return 0
  | .property tr (.stepPropertyFalse i) => write tr none; IO.println s!"property\t{tr.length}\tfalse {i}"; return 0
  | .property tr (.stepPropertyFault i) => write tr none; IO.println s!"property\t{tr.length}\tfault {i}"; return 0
  | .refinement tr (.start k) => write tr none; IO.println s!"start\t{tr.length}\t{occurrenceText k}"; return 0
  | .refinement tr (.step k) => write tr none; IO.println s!"step\t{tr.length}\t{occurrenceText k}"; return 0
  | .hidden tr => IO.println s!"hidden\t{tr.length}"; return 1
  | .gap why => IO.println s!"gap\t{why}"; return 1
  | .large n => IO.println s!"large\t{n}"; return 1

end F0.V11.Search
