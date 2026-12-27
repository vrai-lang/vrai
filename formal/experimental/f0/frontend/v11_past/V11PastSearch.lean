import V11PastQuote
import V11RefineSearch
import V11TemporalSearch

/-!
# Untrusted search for properties of the past and deadlines

Finds the reachable states with `V11RefineSearch`. For a property of the past it then unfolds each state with its
histories, breadth first, and stops at the first one where the formula is false. For a deadline it counts the changes
that are left before the goal, and follows a path that misses it.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open Lean (Json)

inductive FoundP where
  | kept (x : Kept)
  | broken (l : Loop V) (x : Miss)
  /-- A predicate has no value there. -/
  | undefined (at_ : V)
  | failed (why : String)

/-- A state with its history, and the place of the one that it was found from. -/
structure Visit where
  state : V
  memo : Memo
  from_ : Option Nat
  deriving Inhabited

partial def visits (p : Program) (A : Nat → V → Bool) (f : Past Nat) (limit : Nat) : Array Visit × Option Nat :=
  let start := p.starts.foldl (fun st v => add st ⟨v, f.first (A · v), none⟩) #[]
  go start 0
where
  add (st : Array Visit) (x : Visit) : Array Visit :=
    if st.any fun y => y.state.same x.state && y.memo.same x.memo then st else st.push x
  go (st : Array Visit) (i : Nat) : Array Visit × Option Nat :=
    match st[i]? with
    | none => (st, none)
    | some x =>
      if !x.memo.now then (st, some i) else
      if st.size > limit then (st, none) else
      go ((x.state :: legal.steps p x.state).foldl (fun st w =>
        add st ⟨w, f.next (A · w) (x.state.same w) x.memo, some i⟩) st) (i + 1)

partial def pathTo_ (st : Array Visit) (i : Nat) (out : List V) : List V :=
  match st[i]? with
  | none => out
  | some x => match x.from_ with
    | none => x.state :: out
    | some j => pathTo_ st j (x.state :: out)

def past (p : Program) (A : Nat → V → Bool) (f : Past Nat) (limit : Nat) : FoundP :=
  match visits p A f limit with
  | (st, some i) =>
    let path := pathTo_ st i []
    match Loop.of path .stutters with
    | some l => .broken l ⟨path.length - 1, 0⟩
    | none => .failed "an empty path"
  | (st, none) =>
    if st.size > limit then .failed "too many histories" else
    .kept (.past (treeOf (st.foldl (fun (m : Std.TreeMap V (List Memo) V.cmp) x =>
      m.insert x.state (m.getD x.state [] ++ [x.memo])) ∅).toList))

instance : Inhabited Ending := ⟨.stutters⟩

/-- The steps that change the state. -/
def changesFrom (p : Program) (v : V) : List V := (legal.steps p v).filter (!·.same v)

/-- How many changes are left before the goal, where it is always reached. -/
def leftOf (p : Program) (Q : V → Bool) (states : List V) : Std.TreeMap V Nat V.cmp :=
  let rec grow : Nat → Nat → Std.TreeMap V Nat V.cmp → Std.TreeMap V Nat V.cmp
    | 0, _, m => m
    | fuel + 1, n, m =>
      let more := states.filter fun v => !m.contains v && (let ws := changesFrom p v
        !ws.isEmpty && ws.all m.contains)
      if more.isEmpty then m else grow fuel (n + 1) (more.foldl (fun m v => m.insert v n) m)
  grow (states.length + 1) 1 ((states.filter Q).foldl (fun m v => m.insert v 0) ∅)

/-- A path that goes on forever from `v`, off the goal for as long as the deadline runs. The states come last first,
with the place where the last one goes back to. -/
partial def avoid (p : Program) (left : Std.TreeMap V Nat V.cmp) (trigger budget : Nat)
    (seen : List V) (v : V) : List V × Ending :=
  let seen := v :: seen
  match changesFrom p v with
  | [] => (seen, .stutters)
  | w :: ws =>
    let late := fun x => match budget with
      | 0 => true
      | k + 1 => match left.get? x with | none => true | some r => k < r
    let next := ((w :: ws).find? late).getD w
    -- While the deadline runs, only the suffix from the trigger is known
    -- to avoid the goal. A state can occur both before and after it.
    match seen.findIdx? (·.same next) with
    | some d =>
      let i := seen.length - 1 - d
      if budget = 0 ∨ trigger ≤ i then (seen, .back i)
      else avoid p left trigger (budget - 1) seen next
    | none => avoid p left trigger (budget - 1) seen next

def deadline (c : PastContext) (j : JudgedP) (P Q : V → Bool) (k : Nat) (states : List V) : FoundP :=
  let p := c.base
  let left := leftOf p Q states
  let late := fun v => P v && match left.get? v with | some r => k < r | none => true
  match states.find? late with
  | none =>
    -- Only the states from which a deadline runs, and those on the way to the goal.
    let rec reach : Nat → List V → Std.TreeMap V Nat V.cmp → Std.TreeMap V Nat V.cmp
      | 0, _, m => m
      | _, [], m => m
      | fuel + 1, vs, m =>
        let vs := vs.filter (!m.contains ·)
        let m := vs.foldl (fun m v => m.insert v (left.getD v 0)) m
        reach fuel (vs.flatMap fun v => if Q v then [] else changesFrom p v) m
    .kept (.due ⟨k, treeOf (reach (states.length + 1) (states.filter P) ∅).toList⟩)
  | some _ =>
    let witness := (pathsOfP p).findSome? fun path => do
      let v ← path.getLast?
      guard (late v)
      let trigger := path.length - 1
      let (back, e) := avoid p left trigger k path.dropLast.reverse v
      let l ← Loop.of back.reverse e
      -- Each edge before a dead end is a change. Either k+1 changes
      -- suffice, or we have already reached a goal-free loop.
      let x : Miss := ⟨trigger, min (k + 1) (l.states.length - trigger)⟩
      guard (c.refutes j l x)
      return FoundP.broken l x
    witness.getD (.failed "no lasso")
where
  /-- A shortest path to each reachable state. -/
  pathsOfP (p : Program) : List (List V) :=
    let rec go : Nat → List (List V) → List (List V) → List (List V)
      | 0, _, all => all
      | fuel + 1, now, all =>
        let more := now.foldl (fun (new : List (List V)) path => match path.getLast? with
          | none => new
          | some v => (changesFrom p v).foldl (fun new w =>
              if (all ++ new).any fun q => (q.getLast?.map (·.same w)).getD false then new else new ++ [path ++ [w]])
              new) []
        if more.isEmpty then all else go fuel more (all ++ more)
    let starts := p.starts.map ([·])
    go 1000 starts starts

def judgeP (c : PastContext) (states : List V) (limit : Nat) (j : JudgedP) : FoundP :=
  match states.find? (!j.answered ·) with
  | some v => .undefined v
  | none => match j.form with
    | .always f => past c.base j.reads f limit
    | .within k f g => deadline c j (fun v => f.now (j.reads · v)) (fun v => g.now (j.reads · v)) k states

def askedWord : AskedT → String
  | .selected _ => "selected"
  | .constrained => "constrained"
  | .reduced => "reduced"
  | .unfair _ => "unfair"
  | .unsupported _ => "unsupported"

/-- `search <graph> <model> <limit> <certificate>` prints every property with what the older reader says of it, then those
that are judged here, and one tab-separated line for each that either reader judges. It exits with 0 only if each has a
certificate. -/
def mainP (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readP (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  for (k, s) in c.older.standings do IO.println s!"property\t{occurrenceKey k}\t{askedWord s}"
  for j in c.judged do
    IO.println s!"timed\t{occurrenceKey j.at_}\t{match j.form.kind with | .past => "past" | .within k => s!"within {k}"}"
  let states ← match exploreR c.older.refined limit.toNat! with
    | .closed vs => pure vs
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
    | _ => IO.println "older\tfails"; return 1
  IO.println s!"states\t{states.length}"
  let mut entries : List (String × Json) := []
  let mut code := 0
  let ways := waysOf c.older states
  for j in c.older.judged do
    let key := occurrenceKey j.at_
    match judge c.older states ways j with
    | .holds p =>
      entries := entries ++ [(key, .mkObj [("proof", p.toJson)])]
      IO.println s!"holds\t{key}\tarcs {p.arcs.length}"
    | .refuted l =>
      entries := entries ++ [(key, .mkObj [("lasso", l.toJson)])]
      IO.println s!"refuted\t{key}\t{l.states.length}\tolder"
    | _ => IO.println s!"failed\t{key}\tolder"; code := 1
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judgeP c states (100 * limit.toNat!) j with
    | .kept x =>
      entries := entries ++ [(key, .mkObj [("kept", x.toJson)])]
      let size := match x with
        | .past hs => s!"histories {(hs.toList.foldl (fun n (x : V × List Memo) => n + x.2.length) 0)}"
        | .due d => s!"changes {d.changes}"
      IO.println s!"holds\t{key}\t{size}"
    | .broken l x =>
      entries := entries ++ [(key, .mkObj [("broken", missJson l x)])]
      IO.println s!"refuted\t{key}\t{l.states.length}\tat {x.at_} far {x.far}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  IO.FS.writeFile out ((Json.mkObj [("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("properties", .mkObj entries)]).compress ++ "\n")
  return code

end F0.V11.Search
