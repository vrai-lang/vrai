import V11HandleQuote
import CanonicalQuote

/-!
# Ways a claim about handlers could be hidden, misplaced or misnamed

Each is refuted for a model of `controls/handle/post.spock`. `controls/handle/run.py` compiles this beside the
exported graph, compares each model with the Rust engine, and breaks the sources in turn.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.HandleControls
open Surface (Graph)
open SourceSem (Failure)
open F0.Canonical (Coverage)
open F0.V11.Handle

def subject : Graph := inputGraph% "post.json"

def slot.normal : Normal := normal% "post.json" "slot"
def slot.program : Program := handled% "post.json" "slot"

def bag.normal : Normal := normal% "post.json" "bag"
def bag.program : Program := handled% "post.json" "bag"

def loses.normal : Normal := normal% "post.json" "slot_loses"
def loses.program : Program := handled% "post.json" "slot_loses"

def stops.normal : Normal := normal% "post.json" "stops"
def stops.program : Program := handled% "post.json" "stops"

def bounded.normal : Normal := normal% "post.json" "bounded"
def bounded.program : Program := handled% "post.json" "bounded"

def fair.normal : Normal := normal% "post.json" "fair"
def fair.program : Program := handled% "post.json" "fair"

def bounded.limits : List Constraint := handledLimits% "post.json" "bounded"

/-- What the claim about `fair` leaves out, at its place in the source. -/
def fairScope : Coverage := .projected [("fairness", 2)] []

theorem slotBound : BoundH subject "slot" .full slot.normal ⟨slot.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem bagBound : BoundH subject "bag" .full bag.normal ⟨bag.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem losesBound : BoundH subject "slot_loses" .full loses.normal ⟨loses.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem stopsBound : BoundH subject "stops" .full stops.normal ⟨stops.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem boundedBound : BoundH subject "bounded" .full bounded.normal ⟨bounded.program, bounded.limits⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem fairBound : BoundH subject "fair" fairScope fair.normal ⟨fair.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## The verdicts -/

def slotStates : Tree := tree% "post_slot.cert.json"
theorem slotSafe : SafeH subject "slot" .full :=
  safeH (all := slotStates) slotBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def bagStates : Tree := tree% "post_bag.cert.json"
theorem bagSafe : SafeH subject "bag" .full :=
  safeH (all := bagStates) bagBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def boundedStates : Tree := tree% "post_bounded.cert.json"
theorem boundedSafe : SafeH subject "bounded" .full :=
  safeHC (all := boundedStates) boundedBound kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

def fairStates : Tree := tree% "post_fair.cert.json"
theorem fairSafe : SafeH subject "fair" fairScope :=
  safeH (all := fairStates) fairBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

theorem losesFails : ViolationH subject "slot_loses" .full (trace% "post_slot_loses.cert.json")
    (failure% "post_slot_loses.cert.json") := violationH losesBound kernel_rfl%

theorem stopsFails : ViolationH subject "stops" .full (trace% "post_stops.cert.json")
    (failure% "post_stops.cert.json") := violationH stopsBound kernel_rfl%

/-- The same source with the other handler is safe, and with this one it is not. -/
theorem losesUnsafe (scope : Coverage) : ¬ SafeH subject "slot_loses" scope := fun s => exclusiveH s losesFails
theorem stopsUnsafe (scope : Coverage) : ¬ SafeH subject "stops" scope := fun s => exclusiveH s stopsFails

/-- A safe model has no failing trace, whatever the scope that somebody states for it. -/
theorem slotClean (scope tr f) : ¬ ViolationH subject "slot" scope tr f := exclusiveH slotSafe

/-! ## The scope -/

/-- The claim about `fair` may not say that it leaves nothing out, -/
theorem fairNotFull : ¬ SafeH subject "fair" .full := by
  rintro ⟨n, c, b, _⟩
  have := (b.unique fairBound).2.2
  cases this

/-- nor give the place that the setting has once the bindings are gone. -/
theorem fairNotShifted : ¬ SafeH subject "fair" (.projected [("fairness", 0)] []) := by
  rintro ⟨n, c, b, _⟩
  have := (b.unique fairBound).2.2
  simp [fairScope] at this

/-- Without the translation the reader of the normal form says 0. -/
theorem fairInNormal : fair.program.scope = .projected [("fairness", 0)] [] := kernel_rfl%

/-- The constraint of `bounded` is entry 3 of the source, and entry 1 of the normal form. -/
theorem boundedLimits : bounded.normal.limits ⟨bounded.program, bounded.limits⟩ = some [("constraints", 3)] :=
  kernel_rfl%
theorem boundedInNormal : bounded.limits.map (·.source.setting) = [("constraints", 1)] := kernel_rfl%

/-! ## The entries -/

/-- Each binding is used once, at its place in the source, in the order of the source. -/
theorem bagBindings : bag.normal.bindings = [⟨"Clock", "Wrap", 1⟩, ⟨"Net", "Bag", 3⟩] := kernel_rfl%
theorem bagKept : bag.normal.kept = [0, 2, 4, 5] := kernel_rfl%

/-- Whatever is not what `normalize` gives is no normal form. -/
theorem other {n k : Normal} {m : String} (h : normalize subject m = .ok n) (no : n ≠ k) :
    ∀ scope c, ¬ BoundH subject m scope k c :=
  fun _ _ b => no (Except.ok.inj (h.symm.trans b.normal))

theorem droppedBinding (scope c) :
    ¬ BoundH subject "bag" scope { bag.normal with bindings := [⟨"Net", "Bag", 3⟩] } c :=
  other bagBound.normal (fun e => by have := congrArg Normal.bindings e; simp [bagBindings] at this) scope c

theorem misplacedBinding (scope c) :
    ¬ BoundH subject "bag" scope { bag.normal with bindings := [⟨"Clock", "Wrap", 3⟩, ⟨"Net", "Bag", 1⟩] } c :=
  other bagBound.normal (fun e => by have := congrArg Normal.bindings e; simp [bagBindings] at this) scope c

theorem otherHandler (scope c) :
    ¬ BoundH subject "bag" scope { bag.normal with bindings := [⟨"Clock", "Wrap", 1⟩, ⟨"Net", "Slot", 3⟩] } c :=
  other bagBound.normal (fun e => by have := congrArg Normal.bindings e; simp [bagBindings] at this) scope c

/-- An invariant may not go missing. It is entry 4 of the source. -/
theorem droppedInvariant (scope c) : ¬ BoundH subject "bag" scope { bag.normal with kept := [0, 2, 5] } c :=
  other bagBound.normal (fun e => by have := congrArg Normal.kept e; simp [bagKept] at this) scope c

theorem otherFile (scope c) :
    ¬ BoundH subject "bag" scope { bag.normal with path := "controls/handle/other.spock" } c :=
  other bagBound.normal (fun e => by
    have p : bag.normal.path = "controls/handle/post.spock" := kernel_rfl%
    have := congrArg Normal.path e
    simp [p] at this) scope c

/-- The key of the first setting that is left. -/
def first (n : Normal) : String :=
  match n.entries with
  | .set k _ _ :: _ => k.text
  | _ => ""

/-- The normal form of one model does not serve another, although all actions are the same. -/
theorem otherModel (scope c) : ¬ BoundH subject "slot" scope fair.normal c :=
  other slotBound.normal (fun e => by
    have a : first slot.normal = "init" := kernel_rfl%
    have b : first fair.normal = "fairness" := kernel_rfl%
    rw [e, b] at a
    simp at a) scope c

/-! ## What the operations do -/

def state (sent : Int) (full : Bool) (to lost t : Int) (zero one : Bool) : V :=
  .con 0 [.int sent, .con 0 [.bool full, .int to], .int lost, .con 0 [.int t],
    .list [.con 0 [.int 0, .bool zero], .con 0 [.int 1, .bool one]]]

def act (name : String) (args : List V) : Option (List V) :=
  gives slot.program (place slot.normal.graph "State" name) args

/-- `init` has the clock tick once. The instance that the tick gave is the one in the state. -/
theorem starts : slot.program.starts = [state 0 false 0 0 1 false false] := kernel_rfl%

/-- Three operations on two instances: the message carries the time from before the tick. -/
theorem stamped : act "stamp" [state 0 false 0 0 1 false false] = some [state 1 true 1 0 2 false false] :=
  kernel_rfl%

/-- A full network says so. The step is taken, and the message is lost. -/
theorem lost : act "post" [state 1 true 1 0 2 false false, .int 0] = some [state 2 true 1 1 2 false false] :=
  kernel_rfl%

/-- An operation that blocks at the front of a step leaves it not enabled. -/
theorem blocked : act "take" [state 0 false 0 0 1 false false] = some [] := kernel_rfl%
theorem taken : act "take" [state 1 true 1 0 2 false false] = some [state 1 false 0 0 2 false true] := kernel_rfl%

end F0.V11.HandleControls
