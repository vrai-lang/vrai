import V11ComposeQuote
import V11Refuse
import CanonicalQuote
import ComposeStatementV11

/-!
# Handlers, generic functions and refinements in one file

The claims about the models of `controls/compose/mail.spock` and `plain.spock`, with every place as the source has
it. Then ways to misplace, drop or hide a setting, each refuted. `controls/compose/run.py` compiles this beside the
exported graphs, and compares each model with the Rust engine.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.ComposeControls
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Compose
open F0.V11.Handle (Binding)
open ComposeStatementV11
open RefineStatementV11 (Outcome)

def mail : Graph := inputGraph% "mail.json"

/-- The lists of requests that a normal form has, each at its place there and in the source. -/
def settingsOf (n : Normal) (m : String) : List (String × Nat × Option Nat) :=
  n.graph.files.flatMap fun f => f.ast.items.flatMap fun
    | .model x => if x.name.text == m then x.entries.zipIdx.filterMap fun
        | (.refines _ _, i) => some ("refines", i, n.position i)
        | _ => none else []
    | _ => []

/-! ## All three: `hgr`

The entries of the source are `init`, a binding, `next`, a binding, and then the invariants at 4, the step
properties at 5, the requests at 6 and `deadlock` at 7. -/

def hgr.normal : Normal := composed% "mail.json" "hgr"
def hgr.context : RefineContext := composedContext% "mail.json" "hgr"
def hgr.states : Tree := tree% "mail_hgr.cert.json"
def hgr.scope : Coverage := .projected [("step_properties", 5)]
  [(6, ["tally"], ["State", "outside"]), (6, ["tally"], ["State", "counted"])]

theorem hgrBound : BoundQ mail "hgr" .finite hgr.scope hgr.normal hgr.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem hgrCloses : hgr.context.Safe := closes_sound (all := hgr.states) kernel_rfl%
theorem hgrSafe : SafeQ mail "hgr" .finite hgr.scope := ⟨_, _, hgrBound, hgrCloses⟩

def hgr.bindings : List Binding := [⟨"Clock", "Wrap", 1⟩, ⟨"Net", "Bag", 3⟩]
def hgr.steps : Listing := ⟨5, ["grows", "counts"]⟩

/-- **The claim about the whole model.** Nothing is left out: both requests hold, at entry 6 of the source. -/
theorem hgrClaim : Claim mail "hgr" .finite [] hgr.bindings .Full [] (some hgr.steps)
    [(⟨6, 0⟩, .selected), (⟨6, 1⟩, .selected)] (pendingOf hgr.normal "hgr" .finite .safe) .safe :=
  claim (ks := []) (ps := some { hgr.steps with position := 3 }) (rs := [(⟨4, 0⟩, .selected), (⟨4, 1⟩, .selected)])
    (scope := .Full) hgrBound (RefineStatementV11.claim kernel_rfl% (verdict_safe hgrBound hgrCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

theorem hgrOpen : pendingOf hgr.normal "hgr" .finite .safe = [] := kernel_rfl%

/-- Entry `k` of what is read is entry `hgr.normal.kept[k]` of the source, and the rest are the bindings. -/
theorem hgrKept : hgr.normal.kept 8 = [0, 2, 4, 5, 6, 7] := kernel_rfl%

/-- Every entry of the source is a binding at its place or is read, once and in order. -/
theorem hgrConserved : ∃ f x f' y, Handle.Selected mail "hgr" f x ∧ Handle.Selected hgr.normal.graph "hgr" f' y ∧
    Conserved hgr.normal x y := by
  obtain ⟨f, x, one⟩ := selected_busy hgrBound.normal (.inl kernel_rfl%)
  obtain ⟨f', y, there, k⟩ := conserved hgrBound.normal one
  exact ⟨f, x, f', y, one, there, k⟩

/-- The two copies of `count` and the one of `map_seq` are functions of the first pass. -/
theorem hgrCopies : hgr.normal.generic.instances.map (·.function) = ["count", "map_seq"] := kernel_rfl%

/-- Neither pass is enough alone, and neither is the reader. -/
theorem hgrNoHandlers : Specialize.SilentG mail "hgr" := Specialize.silentG_of_unread (n := hgr.normal.generic)
  kernel_rfl% kernel_rfl%
theorem hgrUnread (route) : (readR mail "hgr" route).toOption.isNone = true := by
  cases route <;> exact kernel_rfl%

/-- No claim has the places of the normal form, nor drops a request. -/
theorem hgrMisplaced {idle bindings scope ks ps rs pending out} (h : Claim mail "hgr" .finite idle bindings scope ks
    ps rs pending out) : out = .safe ∧ bindings = hgr.bindings ∧ (∀ r ∈ rs, r.1.position = 6) ∧ rs.length = 2 ∧
      ps = some hgr.steps := by
  cases claim_exclusive hgrClaim h
  obtain ⟨_, rfl, _, _, rfl, rfl, _⟩ := claim_fixed h hgrClaim
  exact ⟨rfl, rfl, by decide, rfl, rfl⟩

/-! ## A request that fails, behind one that is open: `one_fails` -/

def fails.normal : Normal := composed% "mail.json" "one_fails"
def fails.context : RefineContext := composedContext% "mail.json" "one_fails"
def fails.scope : Coverage := .projected []
  [(4, ["fair_tally"], ["State", "outside"]), (4, ["silent"], ["State", "outside"]),
    (4, ["tally"], ["State", "counted"])]
def fails.trace : List V := trace% "mail_one_fails.cert.json"
/-- Entry 4 of the source is entry 2 of what is read. -/
def fails.out : Outcome := .refinementViolation fails.trace (.step ⟨4, 1⟩)
def fails.read : Outcome := .refinementViolation fails.trace (.step ⟨2, 1⟩)

theorem failsBound : BoundQ mail "one_fails" .finite fails.scope fails.normal fails.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem failsBroken : fails.context.Violation fails.trace (.step ⟨2, 1⟩) := brokenR_sound kernel_rfl%
theorem failsFails : ViolationQ mail "one_fails" .finite fails.scope fails.trace (.refinement (.step ⟨4, 1⟩)) :=
  ⟨_, _, failsBound, .step ⟨2, 1⟩, kernel_rfl%, failsBroken⟩

/-- The fair one is not judged, and the last one is open since the failure ends the search. -/
theorem failsClaim : Claim mail "one_fails" .finite [] [⟨"Net", "Slot", 0⟩, ⟨"Clock", "Wrap", 3⟩]
    (.Projected ("refines", 4) []) [] none [(⟨4, 0⟩, .fair), (⟨4, 1⟩, .selected), (⟨4, 2⟩, .selected)]
    (pendingOf fails.normal "one_fails" .finite fails.read) fails.out :=
  claim (ks := []) (ps := none) (rs := [(⟨2, 0⟩, .fair), (⟨2, 1⟩, .selected), (⟨2, 2⟩, .selected)])
    (scope := .Projected ("refines", 2) []) failsBound
    (RefineStatementV11.claim kernel_rfl% (verdict_refinement failsBound failsBroken))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

/-- What is open, at its places and with the text of the source. -/
theorem failsOpen : (pendingOf fails.normal "one_fails" .finite fails.read).map
    (fun q => (q.at_, q.pending.position, Handle.texts q.written.spec, Handle.texts q.written.map)) =
      [(⟨4, 0⟩, 4, ["fair_tally"], ["State", "outside"]), (⟨4, 2⟩, 4, ["tally"], ["State", "counted"])] := kernel_rfl%

theorem failsNeverSafe {scope} : ¬ SafeQ mail "one_fails" .finite scope := fun h => exclusiveQ h failsFails

/-- The failure may not be put on another request, nor on this one at the place where the reader has it. -/
theorem failsNamed : fails.normal.failure (.step ⟨2, 1⟩) = some (.step ⟨4, 1⟩) ∧
    fails.normal.failure (.step ⟨4, 1⟩) = none ∧
      brokenR fails.context fails.trace (.step ⟨2, 0⟩) = false ∧
        brokenR fails.context fails.trace (.step ⟨2, 2⟩) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## A request that stays open: `one_open` -/

def openOne.normal : Normal := composed% "mail.json" "one_open"
def openOne.context : RefineContext := composedContext% "mail.json" "one_open"
def openOne.states : Tree := tree% "mail_one_open.cert.json"
def openOne.scope : Coverage := .projected []
  [(4, ["tally"], ["State", "counted"]), (4, ["fair_tally"], ["State", "outside"])]

theorem openBound : BoundQ mail "one_open" .finite openOne.scope openOne.normal openOne.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem openCloses : openOne.context.Safe := closes_sound (all := openOne.states) kernel_rfl%

theorem openClaim : Claim mail "one_open" .finite [] [⟨"Net", "Slot", 0⟩, ⟨"Clock", "Wrap", 3⟩]
    (.Projected ("refines", 4) []) [] none [(⟨4, 0⟩, .selected), (⟨4, 1⟩, .fair)]
    (pendingOf openOne.normal "one_open" .finite .safe) .safe :=
  claim (ks := []) (ps := none) (rs := [(⟨2, 0⟩, .selected), (⟨2, 1⟩, .fair)])
    (scope := .Projected ("refines", 2) []) openBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe openBound openCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

/-- The claim may not say that the model is covered in full. -/
theorem openNotFull {idle bindings ks ps rs pending} :
    ¬ Claim mail "one_open" .finite idle bindings .Full ks ps rs pending .safe := by
  intro h
  cases (claim_fixed h openClaim).2.2.1

/-! ## Handlers with one other feature -/

def hg.normal : Normal := composed% "mail.json" "hg"
def hg.context : RefineContext := composedContext% "mail.json" "hg"
def hg.states : Tree := tree% "mail_hg.cert.json"
theorem hgBound : BoundQ mail "hg" .finite .full hg.normal hg.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem hgSafe : SafeQ mail "hg" .finite .full := safeQ (all := hg.states) hgBound kernel_rfl%

def hgFalse.normal : Normal := composed% "mail.json" "hg_false"
def hgFalse.context : RefineContext := composedContext% "mail.json" "hg_false"
theorem hgFalseBound : BoundQ mail "hg_false" .finite .full hgFalse.normal hgFalse.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem hgFalseFails : ViolationQ mail "hg_false" .finite .full (trace% "mail_hg_false.cert.json")
    (.state (.predicateFalse 2)) := stateQ hgFalseBound kernel_rfl%

def hr.normal : Normal := composed% "mail.json" "hr"
def hr.context : RefineContext := composedContext% "mail.json" "hr"
def hr.states : Tree := tree% "mail_hr.cert.json"
def hr.scope : Coverage := .projected [] [(4, ["tally"], ["State", "outside"])]
theorem hrBound : BoundQ mail "hr" .finite hr.scope hr.normal hr.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem hrSafe : SafeQ mail "hr" .finite hr.scope := safeQ (all := hr.states) hrBound kernel_rfl%

/-! ## Steps that take the second state -/

def bounded.normal : Normal := composed% "mail.json" "bounded"
def bounded.context : RefineContext := composedContext% "mail.json" "bounded"
def bounded.states : Tree := tree% "mail_bounded.cert.json"
def bounded.scope : Coverage :=
  .projected [("step_properties", 5)] [(6, ["tally"], ["State", "outside"])]
theorem boundedBound : BoundQ mail "bounded" .finite bounded.scope bounded.normal bounded.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem boundedCloses : bounded.context.Safe := closes_sound (all := bounded.states) kernel_rfl%

/-- The step constraint is entry 3 of the source, and the claim lists it there. -/
theorem boundedClaim : Claim mail "bounded" .finite [] [⟨"Net", "Slot", 0⟩, ⟨"Clock", "Wrap", 2⟩] .Full
    [("step_constraints", 3)] (some ⟨5, ["counts"]⟩) [(⟨6, 0⟩, .selected)]
    (pendingOf bounded.normal "bounded" .finite .safe) .safe :=
  claim (ks := [("step_constraints", 1)]) (ps := some ⟨3, ["counts"]⟩) (rs := [(⟨4, 0⟩, .selected)])
    (scope := .Full) boundedBound (RefineStatementV11.claim kernel_rfl% (verdict_safe boundedBound boundedCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

def edge.normal : Normal := composed% "mail.json" "excluded_edge"
def edge.context : RefineContext := composedContext% "mail.json" "excluded_edge"
def edge.trace : List V := trace% "mail_excluded_edge.cert.json"
theorem edgeBound : BoundQ mail "excluded_edge" .finite (.projected [("step_properties", 5)] []) edge.normal
    edge.context := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **A step out of the constraints is judged as well**, although no trace goes on from there. -/
theorem edgeFails : ViolationQ mail "excluded_edge" .finite (.projected [("step_properties", 5)] []) edge.trace
    (.step (.stepPropertyFalse 0)) := stepQ edgeBound kernel_rfl%

def posts.normal : Normal := composed% "mail.json" "steps_false"
def posts.context : RefineContext := composedContext% "mail.json" "steps_false"
theorem postsBound : BoundQ mail "steps_false" .finite (.projected [("step_properties", 4)] []) posts.normal
    posts.context := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem postsFails : ViolationQ mail "steps_false" .finite (.projected [("step_properties", 4)] [])
    (trace% "mail_steps_false.cert.json") (.step (.stepPropertyFalse 1)) := stepQ postsBound kernel_rfl%

/-! ## An empty list of requests -/

def nothing.normal : Normal := composed% "mail.json" "asks_nothing"
def nothing.context : RefineContext := composedContext% "mail.json" "asks_nothing"
def nothing.states : Tree := tree% "mail_asks_nothing.cert.json"
theorem nothingBound : BoundQ mail "asks_nothing" .finite .full nothing.normal nothing.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem nothingCloses : nothing.context.Safe := closes_sound (all := nothing.states) kernel_rfl%

theorem nothingClaim : Claim mail "asks_nothing" .finite [] [⟨"Net", "Slot", 0⟩, ⟨"Clock", "Wrap", 1⟩] .Full []
    none [] (pendingOf nothing.normal "asks_nothing" .finite .safe) .safe :=
  claim (ks := []) (ps := none) (rs := []) (scope := .Full) nothingBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe nothingBound nothingCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

/-- The empty list is a setting: it is read, and it is entry 4 of the source. -/
theorem nothingRecorded : settingsOf nothing.normal "asks_nothing" = [("refines", 2, some 4)] ∧
    requests nothing.normal.graph "asks_nothing" = .ok [] := ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Without effects, over an inherited list -/

def pile : Graph := inputGraph% "plain.json"

def without.normal : Normal := composed% "plain.json" "without"
def without.context : RefineContext := composedContext% "plain.json" "without"
def without.states : Tree := tree% "plain_without.cert.json"
theorem withoutBound : BoundQ pile "without" .finite (.projected [("step_properties", 3)] []) without.normal
    without.context := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem withoutCloses : without.context.Safe := closes_sound (all := without.states) kernel_rfl%

/-- **The empty list replaces the inherited one**, so nothing is asked and nothing is left open. -/
theorem withoutClaim : Claim pile "without" .finite [] [] .Full [] (some ⟨3, ["heavier"]⟩) []
    (pendingOf without.normal "without" .finite .safe) .safe :=
  claim (ks := []) (ps := some ⟨3, ["heavier"]⟩) (rs := []) (scope := .Full) withoutBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe withoutBound withoutCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%

def other.normal : Normal := composed% "plain.json" "other"
def other.context : RefineContext := composedContext% "plain.json" "other"
theorem otherBound : BoundQ pile "other" .finite (.projected [("step_properties", 3)]
    [(4, ["climb"], ["Pile", "as_level"]), (4, ["still"], ["Pile", "as_level"])]) other.normal other.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem otherFails : ViolationQ pile "other" .finite (.projected [("step_properties", 3)]
    [(4, ["climb"], ["Pile", "as_level"]), (4, ["still"], ["Pile", "as_level"])])
      (trace% "plain_other.cert.json") (.refinement (.step ⟨4, 1⟩)) :=
  refinementQ (k := .step ⟨4, 1⟩) otherBound kernel_rfl% kernel_rfl%

end F0.V11.ComposeControls
