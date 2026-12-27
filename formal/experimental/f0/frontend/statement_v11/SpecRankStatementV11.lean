import SpecRank
import InductiveStatementV11

/-! Unsigned, experimental F0017. A complete constrained claim for a single
fair map, one unbound weak goal, and optionally one ranked response. The
helper is evaluated by the model program (Ranked.FairRaw), the goal by the
request expansion. No equality between those tables is assumed. -/
namespace SpecRankStatementV11
open F0.V11 Surface

structure Inventory where
  constraints : List SourceDraft.Setting
  inductive_ : Listing
  request : Occurrence
  spec : List String
  map : List String
  fairness : Nat
  goal : Occurrence
  rankings : Nat
  index : Nat
  rank : String
  helper : String
  property : Option (Nat × Nat × String)
  deriving DecidableEq

/-- Require a complete inventory. Unrelated omissions keep the older projected
answer. No fair request or expansion may disappear in a filter. -/
def inventory (g : Graph) (m : String) (extra : Listing) (d : SpecRank.Reading)
    (a : FairContext) : Option Inventory := do
  let (p, fs) ← (prepare g m).toOption
  guard (!fs.isEmpty)
  let [q] ← (requests g m).toOption | none
  let [f] := a.judged | none
  let [r] := a.all | none
  guard (r.at_ == q.at_ && f.refined.at_ == q.at_)
  let [goal] := f.goals.instances | none
  guard (!goal.strong && goal.names.isEmpty && goal.values.isEmpty &&
    goal.at_.index == 0 && f.goals.vacant.isEmpty)
  let some (rank, helper) := d.entry.level | none
  let prop ← match d.property with
    | none => pure none
    | some j => do
      let some (_, pos) ← (leftOutK p "properties").toOption | none
      pure (some (pos, j, d.witness.source.property))
  let covered := [("refines", q.at_.position), ("rankings", d.position), ("fairness", d.fairness),
    ("inductive", extra.position)] ++ (prop.toList.map fun x => ("properties", x.1))
  guard ((SourceDraft.omitted p).all covered.contains && covered.all (SourceDraft.omitted p).contains)
  return ⟨SourceStatementV11.slots fs, extra, q.at_, q.written.spec.segments.map (·.text),
    q.written.map.segments.map (·.text), d.fairness, goal.at_, d.position, d.index, rank, helper, prop⟩

def Claim (original : Graph) (m : String) (asked : Inventory) : Prop :=
  ∃ g d a, InductiveStatementV11.expand original m = some (g, asked.inductive_) ∧
    inventory g m asked.inductive_ d a = some asked ∧ SpecRank.Proved g m d a

theorem claim {original m asked g d a}
    (expanded : InductiveStatementV11.expand original m = some (g, Inventory.inductive_ asked))
    (bound : inventory g m asked.inductive_ d a = some asked) (ok : SpecRank.Proved g m d a) :
    Claim original m asked := ⟨g, d, a, expanded, bound, ok⟩

end SpecRankStatementV11
