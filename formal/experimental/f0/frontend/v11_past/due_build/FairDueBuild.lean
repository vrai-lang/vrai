import FairDeadlineOrigin
import FairDeadlineCert
import DeadlineSearch
import MissLasso
import V11PastSearch

/-! Untrusted F0030 search for an independently selected ordinary result.
Only certificate arguments leave the search. Failure, including exhaustion,
says nothing about the opposite selection. -/

namespace F0.V11.FairDueBuild
open FairDeadlineStatementV11

abbrev Data := (Tree × Map Way × Deadline) ⊕ (Tree × Loop V)

/-- In the bare product there is one node per state. Remove idle edges at
nodes with an actual exit *before* strong fairness prunes edges. Every
remaining cycle changes state or parks at an original terminal. An idle
edge cannot take a duty, and its disabled marks are on every exit too. -/
private def progressing (net : Search.Net) : List Arc :=
  let exits := Std.HashSet.ofList ((net.arcs.filter fun a => a.src != a.dst).map (·.src))
  net.arcs.filter fun a => a.src != a.dst || !exits.contains a.src

/-- Called on a closed exploration, with the endpoint in the tree. Only
its forward cone matters for the suffix. Keep the original arcs for the
path to a component. Fairness is required on the cycle itself. -/
private def extendMiss (x : Input) (all : Tree) (history : List V) (m : Miss)
    (cap work : Nat) : Option (Loop V) := do
  let n := m.at_ + m.far
  guard (n < cap ∧ n < work)
  guard ((history.drop cap).isEmpty && history.length == n + 1)
  let v ← history[n]?
  guard (all.has v && FairDeadlineCert.complete x all)
  let c := x.context
  let net := Search.unfoldAll c.bare [(v, [])]
  let cs := c.bare.conds
  let (parts, _) := Search.solve cs (List.range net.nodes.size) (progressing net)
  let good := fun (l : Loop V) => (l.run 0).same v && c.fairly l && goesOn c.base l
  parts.findSome? fun arcs => do
    let tour ← Search.lassoIn cs net [0] arcs
    guard (good tour)
    -- Shorten the suffix alone. The endpoint belongs to it, so attach
    -- exactly the n preceding positions, even when values repeat.
    let l := MissLasso.attach (history.take n) (Search.shorten good tour)
    guard (FairDeadlineCert.negative cap work x all history l m = .accepted)
    return l

/-- The state limit bounds exploreR on either path. The selection's cap
and work are the unchanged representation and replay limits of negative. -/
def search (x : Input) (limit cap work : Nat) (ordinary : Ordinary) : Option Data := do
  guard x.context.refined.steps.context.constraints.isEmpty
  let .closed states := Search.exploreR x.context.refined limit | none
  let all := build states
  match ordinary with
  | .holds =>
    let ways ← Search.Deadline.propose x.context x.property states limit
    let .kept (.due d) := Search.judgeP ⟨x.context, [x.property]⟩ states limit x.property | none
    guard (FairDeadlineCert.positive x all ways d)
    return .inl (all, ways, d)
  | .refuted place history t far =>
    guard (place = x.place)
    let l ← extendMiss x all history ⟨t, far⟩ cap work
    return .inr (all, l)

def propose (g : Surface.Graph) (s : Selection) (limit : Nat) : Option Data := do
  let y ← readDeadline g s.model
  search y.input limit s.cap s.work s.ordinary

end F0.V11.FairDueBuild
