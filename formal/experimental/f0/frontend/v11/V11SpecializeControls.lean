import V11SpecializeQuote
import V11SpecializeSem
import V11Refuse
import CanonicalQuote

/-!
# Controls of generic functions and closures

The models of `controls/generic/closures.spock`, one for each rule: what a closure captures, which copy a call gets,
names that hide others, the order of `fold`, where `all` stops, and a fault that it reaches. `controls/generic/run.py`
compiles this beside a freshly exported graph, and then breaks the source in one place after the other.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.SpecializeControls
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Specialize

def subject : Graph := inputGraph% "closures.json"

/-! ## The models -/

def captures.normal : Normal := firstOrder% "closures.json" "captures"
def captures.program : Program := specialized% "closures.json" "captures"
def captures.states : Tree := tree% "closures_captures.cert.json"
theorem capturesBound : BoundG subject "captures" .full captures.normal ⟨captures.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem capturesSafe : SafeG subject "captures" .full :=
  safeG (all := captures.states) capturesBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def kinds.normal : Normal := firstOrder% "closures.json" "kinds"
def kinds.program : Program := specialized% "closures.json" "kinds"
def kinds.states : Tree := tree% "closures_kinds.cert.json"
theorem kindsBound : BoundG subject "kinds" .full kinds.normal ⟨kinds.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem kindsSafe : SafeG subject "kinds" .full :=
  safeG (all := kinds.states) kindsBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def shadows.normal : Normal := firstOrder% "closures.json" "shadows"
def shadows.program : Program := specialized% "closures.json" "shadows"
def shadows.states : Tree := tree% "closures_shadows.cert.json"
theorem shadowsBound : BoundG subject "shadows" .full shadows.normal ⟨shadows.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem shadowsSafe : SafeG subject "shadows" .full :=
  safeG (all := shadows.states) shadowsBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def order.normal : Normal := firstOrder% "closures.json" "order"
def order.program : Program := specialized% "closures.json" "order"
def order.states : Tree := tree% "closures_order.cert.json"
theorem orderBound : BoundG subject "order" .full order.normal ⟨order.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem orderSafe : SafeG subject "order" .full :=
  safeG (all := order.states) orderBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def stops.normal : Normal := firstOrder% "closures.json" "stops"
def stops.program : Program := specialized% "closures.json" "stops"
def stops.states : Tree := tree% "closures_stops.cert.json"
theorem stopsBound : BoundG subject "stops" .full stops.normal ⟨stops.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem stopsSafe : SafeG subject "stops" .full :=
  safeG (all := stops.states) stopsBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def nested.normal : Normal := firstOrder% "closures.json" "nested"
def nested.program : Program := specialized% "closures.json" "nested"
def nested.states : Tree := tree% "closures_nested.cert.json"
theorem nestedBound : BoundG subject "nested" .full nested.normal ⟨nested.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem nestedSafe : SafeG subject "nested" .full :=
  safeG (all := nested.states) nestedBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def inferred.normal : Normal := firstOrder% "closures.json" "inferred"
def inferred.program : Program := specialized% "closures.json" "inferred"
def inferred.states : Tree := tree% "closures_inferred.cert.json"
theorem inferredBound : BoundG subject "inferred" .full inferred.normal ⟨inferred.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem inferredSafe : SafeG subject "inferred" .full :=
  safeG (all := inferred.states) inferredBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

def faults.normal : Normal := firstOrder% "closures.json" "faults"
def faults.program : Program := specialized% "closures.json" "faults"
theorem faultsBound : BoundG subject "faults" .full faults.normal ⟨faults.program, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- `all` asks for the second element here, and that is a division by zero. In `stops` a `false` comes before it. -/
theorem faultsFails : ViolationG subject "faults" .full (trace% "closures_faults.cert.json") (.predicateFault 0) :=
  violationG faultsBound kernel_rfl%

theorem faultsUnsafe (scope : Coverage) : ¬ SafeG subject "faults" scope := fun s => exclusiveG s faultsFails
theorem stopsClean (scope tr f) : ¬ ViolationG subject "stops" scope tr f := exclusiveG stopsSafe

/-! ## A constraint and a setting -/

def bounded.normal : Normal := firstOrder% "closures.json" "bounded"
def bounded.program : Program := specialized% "closures.json" "bounded"
def bounded.limits : List Constraint := specializedLimits% "closures.json" "bounded"
def bounded.states : Tree := tree% "closures_bounded.cert.json"

/-- `properties` is entry 5 of the model in the source. -/
def bounded.scope : Coverage := .projected [("properties", 5)] []

theorem boundedBound : BoundG subject "bounded" bounded.scope bounded.normal ⟨bounded.program, bounded.limits⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem boundedSafe : SafeG subject "bounded" bounded.scope :=
  safeGC (all := bounded.states) boundedBound kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- The constraint is there, and its place is that of the source. -/
theorem boundedLimits : bounded.limits.map (·.source.position) = [3] := kernel_rfl%

theorem boundedNotFull : ¬ SafeG subject "bounded" .full := by
  rintro ⟨n, c, b, _⟩
  have := (b.unique boundedBound).2.2
  cases this

theorem boundedNotShifted : ¬ SafeG subject "bounded" (.projected [("properties", 4)] []) := by
  rintro ⟨n, c, b, _⟩
  have := (b.unique boundedBound).2.2
  simp [bounded.scope] at this

/-! ## Copies

One function has a copy for each list of types, whoever asks for it. A function that no call asks for has none, and
is listed. -/

theorem instances : captures.normal.instances.map (·.name) =
    ["map_seq<Int, Int>", "map_seq<Int, Bool>", "map_seq<Bool, Int>", "map_rec<Int, Int>", "twice<Int>",
     "tagged<Int, Int>", "nothing<Int>", "same<Int>", "same<Seq<Bool>>", "size<Bool>"] := kernel_rfl%

theorem idle : captures.normal.idle = ["unused"] := kernel_rfl%

/-- A formula stays as it is, closures and all. -/
theorem formula : (match captures.normal.graph.files with
    | [f] => f.ast.items.any fun
      | .impl i => i.items.any fun f => f.name.text == "grows" && temporal f && Free.plainFn (freeOf []) f
      | _ => false
    | _ => false) = true := kernel_rfl%

/-- The eight generic functions go, and all other declarations stay at their places. -/
theorem kept : captures.normal.kept = (List.range 20).drop 8 := kernel_rfl%

/-- A form with a copy less is not the form of the source. -/
theorem notForged : specialize subject "captures" ≠
    .ok { captures.normal with instances := captures.normal.instances.drop 1 } := by
  rw [capturesBound.normal]
  intro h
  have := congrArg (·.instances.length) (Except.ok.inj h)
  revert this
  decide

/-! ## What a call site captures

The functions that apply a closure take what it holds from the value. The closures of `step` and `captures` go through
one copy of `map_seq`, and none gets what another holds: `v * g` of `step`, then `v * g`, `v + h` and
`v + self.n + g` of `captures`. -/

def at_ (name : String) : Option Nat := place captures.normal.graph "" name
def ints (xs : List Int) : V := .list (xs.map .int)

theorem heldApart :
    value captures.program (at_ "map_seq<Int, Int>") [ints [1, 2], .con 0 [.int 7]] = .ok (ints [7, 14]) ∧
      value captures.program (at_ "map_seq<Int, Int>") [ints [1, 2], .con 1 [.int 5]] = .ok (ints [5, 10]) ∧
      value captures.program (at_ "map_seq<Int, Int>") [ints [1, 2], .con 2 [.int 7]] = .ok (ints [8, 9]) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## The limits -/

/-- The 128th copy is allowed and the 129th is not. -/
theorem copyLimit (env : Env) : withinLimits env 127 [.int] = true ∧ withinLimits env 128 [.int] = false :=
  ⟨rfl, rfl⟩

def pairs (n : Nat) : Ty := .tuple (List.replicate n .int)

/-- A tuple of 254 has 255 nodes and leaves one. One node more leaves none. -/
theorem nodeLimit (env : Env) : withinLimits env 0 [pairs 254] = true ∧ withinLimits env 0 [pairs 255] = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-- The budget is that of all types of a copy together. -/
theorem nodeLimitShared (env : Env) : withinLimits env 0 [pairs 126, pairs 127] = true ∧
    withinLimits env 0 [pairs 127, pairs 127] = false := ⟨kernel_rfl%, kernel_rfl%⟩

end F0.V11.SpecializeControls
