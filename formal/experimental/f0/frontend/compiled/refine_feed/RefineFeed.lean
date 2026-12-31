import BoundedReach
import Refinement

/-! Proposal only. Resolve the exact ordered requests from source, then
inspect them in the concrete traversal. Only replay can decide. -/
namespace F0.V11.Compiled.RefineFeed

inductive Stop where
  | selection (why : RefinementError)
  | reach (why : ReachStop)
  | concrete
  deriving Repr, DecidableEq

abbrev Proposal := List RefinementBinding × RefinementEvidence

private def digits (n : Nat) := n.log2 / 7 + 1
private def text (s : String) := digits s.utf8ByteSize + s.utf8ByteSize
private def path (p : Surface.Path) :=
  p.segments.foldl (fun n x => n + text x.text) (digits p.segments.length)

-- Charge the typed echo (counts, positions and length-prefixed strings)
-- before copying the binding paths. No supplied label selects a program.
private def reserve (xs : List (Obligation × Option Refined)) (lim : ReachLimits) :
    Except Stop ReachLimits := do
  let mut used := 1 + digits xs.length
  for (o, _) in xs do
    let r := o.request
    used := used + digits r.at_.position + digits r.at_.index +
      path r.written.spec + path r.written.map + text r.specFile +
      text r.mapFile + text r.initFile + text r.nextFile
    if used > lim.bytes then throw (.reach .bytes)
  return { lim with bytes := lim.bytes - used }

def propose (g : Surface.Graph) (m : String) (lim : ReachLimits) : Except Stop Proposal := do
  let s ← (readS g m).mapError (Stop.selection ∘ loadErrorR)
  if !s.context.constraints.isEmpty then throw (.selection .filters)
  let xs ← (placed g m .finite).mapError (Stop.selection ∘ loadErrorR)
  let c := contextR s xs
  if let some why := selectionR c then throw (.selection why)
  -- Even a successful cover cannot discharge settings outside this route.
  unless RefineStatementV11.describes g m .finite .Full [] none c.standings
      s.context.base.scope .safe do throw (.selection .omitted)
  let remaining ← reserve xs lim
  let result ← (BoundedReach.walk c remaining).mapError Stop.reach
  let e ← match result with
    | .concrete (.closed t ..) => pure (RefinementEvidence.holds t)
    | .concrete _ => throw Stop.concrete
    | .refinement tr f => pure (.fails tr f)
  return (xs.map (fun x => bindingFor x.1.request), e)

def replay (g : Surface.Graph) (m : String) (lim : ReachLimits) (p : Proposal) :
    RefinementDecision :=
  checkRefinement g m p.1 ⟨lim.states, lim.steps⟩ p.2

end F0.V11.Compiled.RefineFeed
