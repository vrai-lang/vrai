import V11ProbQuote
import V11BranchSearch

/-!
# Untrusted search for properties about chances

Finds the reachable states with `V11RefineSearch`, and gives the states their numbers from the target backwards. Where a property
fails it adds the first start with that answer.

Nothing here is imported by a proof, and what it writes is checked again.
-/

namespace F0.V11.Search
open Lean (Json)

inductive FoundQ where
  | holds (x : Odds)
  | fails (x : Odds) (start : V)
  /-- The goal has no value there. -/
  | undefined (at_ : V)
  | failed (why : String)

def oddsOf (c : ProbContext) (states : List V) (j : JudgedQ) : Odds :=
  let choices := c.base.choices
  let draws := ranks states j.reads fun has v => let cs := choices v; !cs.isEmpty && cs.all (·.any has)
  let leads (T G : V → Bool) := ranks states T fun has v => G v && (choices v).any (·.any has)
  match j.ask with
  | .positivelyAll => ⟨draws, .leaf⟩
  | .positivelyExists => ⟨.leaf, leads j.reads fun _ => true⟩
  | .almostSurely => ⟨draws, leads (fun v => (draws.find v).isNone) (!j.reads ·)⟩

def judgeQ (c : ProbContext) (states : List V) (j : JudgedQ) : FoundQ :=
  match states.find? (!j.answered ·) with
  | some v => .undefined v
  | none =>
    let x := oddsOf c states j
    if !c.decided j (build states) x then .failed "the numbers are wrong" else
    match c.base.starts.find? (!x.value · j.ask) with
    | none => .holds x
    | some v => .fails x v

/-- `search <graph> <model> <limit> <certificate>` prints every property with what the oldest reader says of it, then those
that this one judges, and one tab-separated line for each of them. It exits with 0 only if each has a certificate. What
only an older reader judges is left to its own search. -/
def mainQ (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let c ← match readQ (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  let old := c.older.older.older
  for (k, s) in old.standings do IO.println s!"property\t{occurrenceKey k}\t{askedWord s}"
  for j in c.judged do IO.println s!"judged\t{occurrenceKey j.at_}\tchances"
  let states ← match exploreR old.refined limit.toNat! with
    | .closed vs => pure vs
    | .gap why => IO.println s!"older\tgap {why}"; return 1
    | .large n => IO.println s!"older\tlarge {n}"; return 1
    | _ => IO.println "older\tfails"; return 1
  IO.println s!"states\t{states.length}"
  let mut entries : List (String × Json) := []
  let mut code := 0
  for j in c.judged do
    let key := occurrenceKey j.at_
    match judgeQ c states j with
    | .holds x => entries := entries ++ [(key, .mkObj [("odds", x.toJson)])]; IO.println s!"holds\t{key}"
    | .fails x v =>
      entries := entries ++ [(key, .mkObj [("odds", x.toJson), ("start", v.toJson)])]
      IO.println s!"refuted\t{key}"
    | .undefined _ => IO.println s!"undefined\t{key}"; code := 1
    | .failed why => IO.println s!"failed\t{key}\t{why}"; code := 1
  IO.FS.writeFile out ((Json.mkObj [("policy", Json.str policy), ("model", .str model), ("failure", .null),
    ("states", .arr (states.map V.toJson).toArray), ("properties", .mkObj entries)]).compress ++ "\n")
  return code

end F0.V11.Search
