import RefineConstrained
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.RefineConstrained.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``FilteredDecision, ``replayCut, ``replayCut_sound, ``capLimits, ``checkCut,
      ``checkCut_sound, ``checkCut_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def state (n : Int) : V := .con 0 [.int n]
def one : Tree := .node .leaf (state 0) .leaf
def pair : Tree := .node one (state 1) .leaf

def binding (name : String) (index : Nat := 0) (pos : Nat := 4) : RefinementBinding :=
  ⟨⟨pos, index⟩, ["limit", "cap"], ["Point", name], "target.spock", "source.spock",
    "target.spock", "target.spock"⟩

def same : FilteredDecision → FilteredDecision → Bool
  | .refused x, .refused y => decide (x = y)
  | .full_constrained fs rs .safe, .full_constrained gs ss .safe =>
    decide (fs = gs ∧ rs = ss)
  | .full_constrained fs rs (.refinementViolation tr f),
      .full_constrained gs ss (.refinementViolation us h) =>
    decide (fs = gs ∧ rs = ss ∧ tr = us ∧ f = h)
  | _, _ => false

def describe : FilteredDecision → String
  | .refused why => s!"refused {repr why}"
  | .full_constrained fs rs .safe => s!"full_constrained safe {fs} maps={rs.length}"
  | .full_constrained fs _ (.refinementViolation tr f) =>
    let kind := match f with | .start _ => "start" | .step _ => "step"
    s!"full_constrained {kind} {fs} states={tr.length} at={f.at_.position}.{f.at_.index}"
  | _ => "unexpected outcome"

def expect (g : Surface.Graph) (m tag : String) (fs : FilterLabels)
    (maps : List RefinementBinding) (e : RefinementEvidence) (error : Option RefinementError := none)
    (lim : RefinementLimits := ⟨8, 8⟩) : IO Unit := do
  let got := checkCut g m fs maps lim e
  let want : FilteredDecision := match error with
    | some why => .refused why
    | none => .full_constrained fs (maps.map fun b => (b.slot, .selected)) (refinementOutcome e)
  let detail := s!"{m} {tag} expected {describe want}, got {describe got}"
  unless same got want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def run : IO Unit := do
  let json ← IO.FS.readFile "source.json"
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let early := (("constraints", 3), "early")
  let middle := (("constraints", 3), "middle")
  let wide := (("constraints", 3), "wide")
  let first := (("step_constraints", 5), "first")
  let up := (("step_constraints", 5), "up")
  let stay := (("step_constraints", 5), "stay")
  let forward := [binding "flat", binding "exact" 1]
  let backward := [binding "exact", binding "flat" 1]
  let single := [binding "exact"]
  let cover := RefinementEvidence.holds one
  let edge := RefinementEvidence.fails ([2, 1, 0].map state) (.step ⟨4, 0⟩)
  let second := RefinementEvidence.fails ([2, 1, 0].map state) (.step ⟨4, 1⟩)
  expect g "pruned" "stop before bad edge" [early] forward cover
  expect g "swapped_safe" "other map order" [early] backward cover
  expect g "step_pruned" "reject first edge" [wide, stay, up] forward cover
  expect g "other_map" "mapped stutter" [middle] [binding "flat"] (.holds pair)
  expect g "single" "admitted edge" [wide] single edge
  expect g "at_cut" "excluded state" [middle] single edge
  expect g "edge_cut" "excluded edge" [wide, first, up] single edge
  expect g "step_only" "step filter alone" [(("step_constraints", 2), "first")]
    [binding "exact" 0 3] (.fails ([2, 1, 0].map state) (.step ⟨3, 0⟩))
  expect g "start_cut" "excluded start" [middle] single (.fails [state 2] (.start ⟨4, 0⟩))
  expect g "before_cut" "stop early" [early] single cover
  expect g "before_cut" "crossed cut" [early] single edge (some .invalidTrace)
  expect g "at_cut" "unmapped exit" [middle] single (.holds pair) (some .illegalEdge)
  expect g "edge_cut" "unmapped exit" [wide, first, up] single (.holds pair) (some .illegalEdge)
  expect g "at_cut" "missing inside successor" [middle] single cover (some .closure)
  expect g "step_pruned" "lost" [wide, up] forward cover (some .filters)
  expect g "step_pruned" "swapped within slot" [wide, up, stay] forward cover (some .filters)
  expect g "step_pruned" "invented" [wide, stay, up, first] forward cover (some .filters)
  expect g "pruned" "no filters" [] forward cover (some .filters)
  expect g "pruned" "wrong map" [early] backward cover (some .binding)
  expect g "outside" "wrong occurrence" [middle] forward edge (some .wrongOccurrence)
  expect g "outside" "other map pending" [middle] forward second (some .pending)
  expect g "reversed" "other map pending" [wide, first, up] backward edge (some .pending)
  expect g "pruned" "raw edge budget" [early] forward cover (some .stepLimit) ⟨1, 0⟩
  expect g "plain" "unfiltered source" [early] [binding "flat" 0 2] cover (some .filters)

  let pairJson ← IO.FS.readFile "limited_ref.json"
  let lang ← IO.ofExcept (Lean.Json.parse pairJson >>= Surface.decodeGraph)
  let goal : RefinementBinding :=
    ⟨⟨3, 0⟩, ["limit", "goal"], ["State", "project"], "limit.spock",
      "limited_ref.spock", "limit.spock", "limit.spock"⟩
  expect lang "limited_ref_ok" "language pair" [(("constraints", 2), "initial")] [goal] cover
  expect lang "limited_ref_bad" "language pair" [(("constraints", 2), "through_two")] [goal]
    (.fails ([2, 1, 0].map state) (.step ⟨3, 0⟩))

end F0.V11.Compiled.RefineConstrained.Controls

def main : IO Unit := F0.V11.Compiled.RefineConstrained.Controls.run
