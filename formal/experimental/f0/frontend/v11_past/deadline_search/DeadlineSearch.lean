import V11PastCert
import V11TemporalSearch

/-!
Untrusted continuation search for deadlines. Only a proposed map leaves this
module. Failure of the stronger search says nothing about absence of ordinary
fair runs.
-/

namespace F0.V11.Search.Deadline

/-- The bare product has no formula marks. Each fairness clause reserves two
slots, even when weak. Test for a dead end before strong fairness prunes arcs. -/
private def mark (p : Program) (net : Net) (fresh : Nat) (a : Arc) : Option Arc := do
  let (v, _) ← net.nodes[a.src]?
  let (w, _) ← net.nodes[a.dst]?
  if !w.same v || (legal.steps p v).all (·.same v) then
    return { a with marks := fresh :: a.marks }
  return a

private def good (c : TemporalContext) (l : Loop V) : Bool :=
  l.stem.isEmpty && c.fairly l && goesOn c.base l

/-- Route within each component so the lasso starts on its cycle. The same
obligations guide the tour and every attempted deletion, including a new
closing edge when the head or last state changes. -/
private def seeds (c : TemporalContext) (states : List V) : Option (List (Loop V)) := do
  let net := unfoldAll c.bare (states.map (·, []))
  guard (net.nodes.size == states.length)
  let fresh := 2 * c.fairness.clauses.length
  let cs := c.bare.conds ++ [.often fresh]
  let marked ← net.arcs.mapM (mark c.base net fresh)
  let (parts, _) := solve cs (List.range net.nodes.size) marked
  parts.mapM fun arcs => do
    let l ← lassoIn cs { net with arcs } (arcs.map (·.src)) arcs
    guard (good c l)
    let short := shorten (good c) l
    guard (good c short)
    return short

/-- Each round links only to earlier rounds. Loop heads have rank zero. -/
private def grow (p : Program) (states : List V) (loops : List (Loop V)) : Map Way :=
  let steps := states.flatMap fun v => (legal.steps p v).map (v, ·)
  let rec add (fuel rank : Nat) (m : Std.TreeMap V Way V.cmp) :=
    match fuel with
    | 0 => m
    | fuel + 1 =>
      let more := steps.filter fun (v, w) => !m.contains v && m.contains w
      if more.isEmpty then m else
        add fuel (rank + 1) (more.foldl (fun acc (v, w) => acc.insert v (.step rank w)) m)
  let initial := loops.foldl (fun m l => m.insert l.head (.loop l)) (∅ : Std.TreeMap V Way V.cmp)
  treeOf (add states.length 1 initial).toList

/-- Replay the entire proposal, including every loop and every ranked link. -/
def replay (c : TemporalContext) (all : Tree) (ways : Map Way) : Bool :=
  closes c all ways && ways.toList.all fun entry => match entry.2 with
    | .loop l => goesOn c.base l
    | .step .. => true

/-- Propose ways for exactly the reachable set of an unconstrained model.
Check the bounded exploration before unfolding the bare product. A missing
state, exhausted limit, undefined predicate or action, or any failed replay
returns `none` (incomplete). -/
def propose (c : TemporalContext) (j : JudgedP) (states : List V) (limit : Nat) : Option (Map Way) := do
  guard (c.refined.steps.context.constraints.isEmpty && decide (states.length ≤ limit))
  let .closed reached := exploreR c.refined limit | none
  let requested := states.foldl (fun m v => m.insert v ()) (∅ : Std.TreeMap V Unit V.cmp)
  guard (requested.size == reached.length && reached.all requested.contains)
  guard (reached.all fun v =>
    j.answered v && c.fairness.clauses.all fun k => isOk (c.fairness.changes k v))
  let loops ← seeds c reached
  let ways := grow c.base reached loops
  guard (replay c (build reached) ways)
  return ways

end F0.V11.Search.Deadline
