import FairDueSeal
import DueSealEdge
import CanonicalQuote
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace FairDueSeal.Controls
open Surface F0.V11 FairDeadlineStatementV11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def file : Graph := inputGraph% "deadline.json"
def early : Graph := inputGraph% "early.json"
def resetGraph : Graph := inputGraph% "resetGraph.json"
def swapped : Graph := inputGraph% "swapped.json"
def late : Graph := inputGraph% "late.json"
def ordered : Graph := inputGraph% "ordered.json"
def reversed : Graph := inputGraph% "reversed.json"
def branch : Graph := inputGraph% "branch.json"

def a : V := .con 0 [.int 0]
def b : V := .con 0 [.int 1]
def z : V := .con 0 [.int 2]
def extra : V := .con 0 [.int 3]
def direct : Tree := .node .leaf a (.node .leaf z .leaf)
def ways : Map Way := .node .leaf a (.step 1 z) (.node .leaf z (.loop ⟨[], z, []⟩) .leaf)
def ranks : Deadline := ⟨1, .node .leaf a 1 (.node .leaf z 0 .leaf)⟩
def kept : Candidate := .positive direct ways ranks
def parent : Selection := ⟨"deadline_ok", 4, 100, .holds⟩

def detour : Tree := .node (.node .leaf a .leaf) b (.node .leaf z .leaf)
def history := [a, a, b, z]
def witness : Loop V := ⟨[a, a, b], z, []⟩
def missed : Candidate := .negative detour history witness ⟨0, 3⟩
def site : Occurrence := ⟨3, 0⟩
def child : Selection := ⟨"deadline_bad", 4, 200, .refuted site history 0 3⟩

inductive Status where
  | unsupported | exhausted | invalid | holds | violated | wrongReceipt
  deriving DecidableEq

def observe (s : Selection) : Result → Status
  | .unsupported => .unsupported
  | .exhausted => .exhausted
  | .invalid => .invalid
  | .accepted r out =>
    if r.selection = s ∧ r.semantic.place = site ∧ out.ordinary site = s.ordinary then
      match out with
      | .holds => .holds
      | .refuted .. => .violated
    else .wrongReceipt

theorem exported :
    observe parent (check file parent kept) = .holds ∧
    observe child (check file child missed) = .violated := by decide +kernel

/-- These switches exist only in the controls. Keep the actual selection,
candidate and graph fixed on both sides of each discrimination. -/
inductive Omit where
  | model | body | duty | closure | crossing | position | indices | repeats

def agrees (hole : Omit) (got want : Ordinary) : Bool :=
  match hole, got, want with
  | .position, .refuted _ h i j, .refuted _ h' i' j' => decide (h = h' ∧ i = i' ∧ j = j')
  | .indices, .refuted p h _ _, .refuted p' h' _ _ => decide (p = p' ∧ h = h')
  | .repeats, .refuted p _ i j, .refuted p' _ i' j' => decide (p = p' ∧ i = i' ∧ j = j')
  | _, _, _ => decide (got = want)

def weakened (hole : Omit) (g : Graph) (s : Selection) (c : Candidate) : Bool :=
  let model := match hole with | .model => child.model | _ => s.model
  match readDeadline g model with
  | none => false
  | some y =>
    let x := y.input
    let test := match hole, c with
      | .body, _ =>
        match readDeadline file s.model with
        | some old => c.validate { x with table := old.input.table } s
        | none => FairDeadlineCert.Result.rejected
      | .duty, _ =>
        match readDeadline resetGraph s.model with
        | some old => c.validate { x with expansion := old.input.expansion } s
        | none => FairDeadlineCert.Result.rejected
      | .closure, .negative all h l m => DueSealEdge.negative s.cap s.work x all h l m
      | .crossing, .negative all h l m => DueSealEdge.noCut s.cap s.work x all h l m
      | _, _ => c.validate x s
    decide (test = .accepted) && agrees hole (c.outcome.ordinary x.place) s.ordinary

def discriminates (hole : Omit) (g : Graph) (s : Selection) (c : Candidate) : Bool :=
  decide (observe s (check g s c) = .invalid) && weakened hole g s c

-- Replay the child's proof against the parent. Only the selected model changes.
theorem selected_model :
    discriminates .model file { child with model := parent.model } missed = true := by decide +kernel

-- Same declaration, slots and k. The new body makes the response timely at b.
theorem changed_body :
    discriminates .body early parent kept = true ∧
    discriminates .body early child missed = true := by decide +kernel

-- Both original actions idle at z. Make direct reset to a, then exchange
-- the two models' duties. Only the stale expansion lets the cycle idle at z.
theorem swapped_duties :
    observe child (check resetGraph child missed) = .violated ∧
    discriminates .duty swapped child missed = true := by decide +kernel

-- A pure permutation can preserve fairness. Both proofs still work, but
-- exchanging two duties cannot return the same bound request. Even when
-- comparing just strengths, accepting the old order requires relaxing order.
def strengths (g : Graph) : Option (List Bool) :=
  match check g child missed with
  | .accepted r (.refuted ..) => some (r.expansion.instances.map (·.strong))
  | _ => none

theorem duty_order :
    strengths ordered = some [false, true] ∧ strengths reversed = some [true, false] ∧
    strengths reversed ≠ strengths ordered ∧
    (strengths reversed).map List.reverse = strengths ordered := by decide +kernel

-- Only the closure lookup in the mutant sees the missing state. The witness,
-- tree traversal, work charge, diagnostics, cut and replay are unchanged.
theorem missing_successor :
    let all := Tree.node detour extra .leaf
    observe child (check branch child (.negative all history witness ⟨0, 3⟩)) = .violated ∧
    discriminates .closure branch child missed = true := by decide +kernel

theorem property_position :
    discriminates .position file { child with ordinary := .refuted ⟨4, 0⟩ history 0 3 } missed = true :=
  by decide +kernel

theorem alternate_cut :
    let other := Candidate.negative detour history witness ⟨1, 2⟩
    let changed := { child with ordinary := .refuted site history 1 2 }
    observe changed (check file changed other) = .violated ∧
    discriminates .indices file child other = true := by decide +kernel

-- Move the repeat without changing the length, trigger, endpoint or cut.
theorem ordered_history :
    discriminates .repeats file child
      (.negative detour [a, b, b, z] ⟨[a, b, b], z, []⟩ ⟨0, 3⟩) = true := by decide +kernel

-- The goal is now absent even at z. Replay alone still accepts a late
-- endpoint one stutter past the first crossing. A smaller cap stops earlier.
theorem crossing :
    let h := history ++ [z]
    let proposal := Candidate.negative detour h witness ⟨0, 4⟩
    let request := { child with cap := 5, ordinary := .refuted site h 0 4 }
    discriminates .crossing late request proposal = true ∧
    observe request (check late { request with cap := 4 } proposal) = .exhausted := by decide +kernel

-- Four replay positions, four stored states at 12 each, three nodes at 6 each.
theorem limits :
    observe child (check file { child with model := "absent" } missed) = .unsupported ∧
    observe child (check file { child with cap := 3 } missed) = .exhausted ∧
    observe child (check file { child with work := 69 } missed) = .exhausted ∧
    observe { child with work := 70 } (check file { child with work := 70 } missed) = .violated :=
  by decide +kernel

open Lean in
run_cmd do
  for root in [``Candidate.validate_sound, ``check_sound, ``exported, ``selected_model,
      ``changed_body, ``swapped_duties, ``duty_order, ``missing_successor, ``property_position,
      ``alternate_cut, ``ordered_history, ``crossing, ``limits] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end FairDueSeal.Controls
