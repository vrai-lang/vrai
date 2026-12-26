import V11BranchQuote
import V11PastSearch

/-!
# Untrusted search for properties of branching time

Finds the reachable states with `V11RefineSearch`, and gives each state its number for each operator of the formula, from the
goal backwards. Where the property fails it adds what the engine shows: a shortest path for `always_branch`, a run for
`inevitably` or as many changes as its bound, and else the start where the formula is false.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open Lean (Json)

inductive FoundW where
  | holds (m : Marks)
  | fails (m : Marks) (e : Failing)
  /-- A predicate has no value there. -/
  | undefined (at_ : V)
  | failed (why : String)

/-- The numbers of the states: 0 at the goal, and then `more` says which states follow those that have one. -/
def ranks (states : List V) (Q : V → Bool) (more : (V → Bool) → V → Bool) : Map Nat :=
  let rec grow : Nat → Nat → Std.TreeMap V Nat V.cmp → Std.TreeMap V Nat V.cmp
    | 0, _, m => m
    | fuel + 1, n, m =>
      let next := states.filter fun v => !m.contains v && more m.contains v
      if next.isEmpty then m else grow fuel (n + 1) (next.foldl (fun m v => m.insert v n) m)
  treeOf (grow (states.length + 1) 1 ((states.filter Q).foldl (fun m v => m.insert v 0) ∅)).toList

def near (p : Program) (states : List V) (Q : V → Bool) : Map Nat :=
  ranks states Q fun has v => (legal.steps p v).any has

def forced (p : Program) (states : List V) (Q : V → Bool) : Map Nat :=
  ranks states Q fun has v => let ws := changesFrom p v; !ws.isEmpty && ws.all has

def marksOf (p : Program) (A : Nat → V → Bool) (states : List V) : Branch Nat → Marks
  | .atom _ => .leaf
  | .not f | .possiblyNext f => marksOf p A states f
  | .and f g | .or f g | .implies f g => .two (marksOf p A states f) (marksOf p A states g)
  | .possibly f | .possiblyWithin _ f => let m := marksOf p A states f; .ranked (near p states (f.value (legal.steps p) A m)) m
  | .alwaysBranch f | .alwaysWithin _ f => let m := marksOf p A states f; .ranked (near p states (!f.value (legal.steps p) A m ·)) m
  | .inevitably f | .inevitablyWithin _ f => let m := marksOf p A states f; .ranked (forced p states (f.value (legal.steps p) A m)) m
  | .potentiallyAlways f => let m := marksOf p A states f; .ranked (forced p states (!f.value (legal.steps p) A m ·)) m

/-- A run from `v` through states without a number. The states come last first. -/
partial def adrift (p : Program) (r : Map Nat) (seen : List V) (v : V) : List V × Ending :=
  let seen := v :: seen
  match (changesFrom p v).find? fun w => (r.find w).isNone with
  | none => (seen, .stutters)
  | some w => match seen.reverse.findIdx? (·.same w) with
    | some i => (seen, .back i)
    | none => adrift p r seen w

/-- The same for a bound: each step changes the state, and goes where the goal is too far for the changes that are left. When
none is left the states so far are a path, last first. A run that comes back or ends before that never reaches the goal. -/
partial def late (p : Program) (r : Map Nat) (k : Nat) (seen : List V) (v : V) : List V × Option Ending :=
  let seen := v :: seen
  match (changesFrom p v).find? fun w => !soon r (k - 1) w with
  | none => (seen, if k = 0 then none else some .stutters)
  | some w => if k = 0 then (seen, none) else match seen.reverse.findIdx? (·.same w) with
    | some i => (seen, some (.back i))
    | none => late p r (k - 1) seen w

def showing (p : Program) (A : Nat → V → Bool) (form : Branch Nat) (m : Marks) (v : V) : Failing :=
  match form, m with
  | .alwaysBranch f, .ranked _ m | .alwaysWithin _ f, .ranked _ m =>
    match (deadline.pathsOfP p).find? fun path => match path.getLast? with
      | some w => !f.value (legal.steps p) A m w
      | none => false with
    | some path => .path path.reverse
    | none => .start v
  | .inevitably _, .ranked r _ =>
    let (back, e) := adrift p r [] v
    match Loop.of back.reverse e with
    | some l => .run l
    | none => .start v
  | .inevitablyWithin k _, .ranked r _ =>
    match late p r k [] v with
    | (back, none) => .path back
    | (back, some e) => ((Loop.of back.reverse e).map .run).getD (.start v)
  | _, _ => .start v

def judgeW (c : BranchContext) (states : List V) (j : JudgedW) : FoundW :=
  match states.find? (!j.answered ·) with
  | some v => .undefined v
  | none =>
    let m := marksOf c.base j.reads states j.form
    match c.base.starts.find? (!j.value c m ·) with
    | none => .holds m
    | some v =>
      let e := showing c.base j.reads j.form m v
      if c.shown j m e then .fails m e else .failed "nothing shows the failure"

def Failing.word : Failing → String
  | .start _ => "start"
  | .path tr => s!"path {tr.length}"
  | .run l => s!"run {l.states.length}"

/-- `search <graph> <model> <limit> <certificate>` prints every property with what the oldest reader says of it, then those
that the reader of the past and this one judge, and one tab-separated line for each that any of them judges. It exits with 0
only if each has a certificate. -/
def mainW (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readW (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  let old := c.older.older
  for (k, s) in old.standings do IO.println s!"property\t{occurrenceKey k}\t{askedWord s}"
  for j in c.older.judged do IO.println s!"judged\t{occurrenceKey j.at_}\tpast"
  for j in c.judged do IO.println s!"judged\t{occurrenceKey j.at_}\tbranching"
  let states ← match exploreR old.refined limit.toNat! with
    | .closed vs => pure vs
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
    | _ => IO.println "older\tfails"; return 1
  IO.println s!"states\t{states.length}"
  let mut entries : List (String × Json) := []
  let mut code := 0
  let ways := waysOf old states
  for j in old.judged do
    let key := occurrenceKey j.at_
    match judge old states ways j with
    | .holds p => entries := entries ++ [(key, .mkObj [("proof", p.toJson)])]; IO.println s!"holds\t{key}"
    | .refuted l => entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]; IO.println s!"refuted\t{key}\tolder"
    | _ => IO.println s!"failed\t{key}"; code := 1
  for j in c.older.judged do
    let key := occurrenceKey j.at_
    match judgeP c.older states (100 * limit.toNat!) j with
    | .kept x => entries := entries ++ [(key, .mkObj [("kept", x.toJson)])]; IO.println s!"holds\t{key}"
    | .broken l x => entries := entries ++ [(key, .mkObj [("broken", missJson l x)])]; IO.println s!"refuted\t{key}\tolder"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .failed _ => IO.println s!"failed\t{key}"; code := 1
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judgeW c states j with
    | .holds m => entries := entries ++ [(key, .mkObj [("marks", m.toJson)])]; IO.println s!"holds\t{key}"
    | .fails m e =>
      entries := entries ++ [(key, .mkObj [("marks", m.toJson), ("failing", e.toJson)])]
      IO.println s!"refuted\t{key}\t{Failing.word e}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  IO.FS.writeFile out ((Json.mkObj [("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("properties", .mkObj entries)]).compress ++ "\n")
  return code

end F0.V11.Search
