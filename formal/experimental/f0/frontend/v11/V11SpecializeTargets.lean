import V11SpecializeQuote
import V11SpecializeSem
import V11Refuse
import CanonicalQuote

/-!
# The two models of `spock/examples/generic_pipeline.spock`

`calibrated_batch` is safe, and the claim leaves nothing out. `unclipped_gain` breaks `within_limits`, as its `expect`
says. The claim about it lists `expect` as not read, at its place in the source. Then what the generated functions compute,
for every sequence and every gain. `controls/generic/run.py` compiles this beside a freshly exported graph.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.SpecializeTargets
open Surface (Graph)
open F0.Canonical (Coverage)
open SourceSem (Res)
open F0.V11.Specialize

def pipeline.graph : Graph := inputGraph% "generic_pipeline.json"

/-! ## calibrated_batch -/

def calibrated.normal : Normal := firstOrder% "generic_pipeline.json" "calibrated_batch"
def calibrated.program : Program := specialized% "generic_pipeline.json" "calibrated_batch"

theorem calibratedNormal : specialize pipeline.graph "calibrated_batch" = .ok calibrated.normal := kernel_rfl%
theorem calibratedBound :
    BoundG pipeline.graph "calibrated_batch" .full calibrated.normal ⟨calibrated.program, []⟩ :=
  ⟨calibratedNormal, kernel_rfl%, kernel_rfl%⟩

def calibrated.states : Tree := tree% "generic_pipeline_calibrated_batch.cert.json"

/-- **The calibration that clamps keeps every reading within the limits.** -/
theorem calibratedSafe : SafeG pipeline.graph "calibrated_batch" .full :=
  safeG (all := calibrated.states) calibratedBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

theorem calibratedClean (scope tr f) : ¬ ViolationG pipeline.graph "calibrated_batch" scope tr f :=
  exclusiveG calibratedSafe

/-! ## unclipped_gain -/

def unclipped.normal : Normal := firstOrder% "generic_pipeline.json" "unclipped_gain"
def unclipped.program : Program := specialized% "generic_pipeline.json" "unclipped_gain"

/-- `expect` is entry 4 of the model in the source. -/
def unclipped.scope : Coverage := .projected [("expect", 4)] []

theorem unclippedNormal : specialize pipeline.graph "unclipped_gain" = .ok unclipped.normal := kernel_rfl%
theorem unclippedBound :
    BoundG pipeline.graph "unclipped_gain" unclipped.scope unclipped.normal ⟨unclipped.program, []⟩ :=
  ⟨unclippedNormal, kernel_rfl%, kernel_rfl%⟩

/-- A state of the model. -/
def state (a b c gain : Int) : V := .con 0 [.list [.int a, .int b, .int c], .int gain]

/-- Raise the gain to 2, and calibrate twice. The last state comes first. -/
def unclipped.trace : List V := [state 4 8 12 2, state 2 4 6 2, state 1 2 3 2, state 1 2 3 1]

/-- **The calibration that does not clamp breaks `within_limits`**, the first invariant of the model. -/
theorem unclippedFails :
    ViolationG pipeline.graph "unclipped_gain" unclipped.scope unclipped.trace (.predicateFalse 0) :=
  violationG unclippedBound kernel_rfl%

/-- The search proposes the same trace. -/
theorem unclippedProposed : trace% "generic_pipeline_unclipped_gain.cert.json" = unclipped.trace := kernel_rfl%

theorem unclippedUnsafe (scope : Coverage) : ¬ SafeG pipeline.graph "unclipped_gain" scope :=
  fun s => exclusiveG s unclippedFails

/-- No claim about it may hide that `expect` is not read. -/
theorem unclippedNotFull (tr f) : ¬ ViolationG pipeline.graph "unclipped_gain" .full tr f := by
  rintro ⟨n, c, b, _⟩
  have := (b.unique unclippedBound).2.2
  cases this

/-! ## What the first-order form is -/

theorem calibratedInstances :
    calibrated.normal.instances.map (fun i => (i.function, i.name)) = [("map_seq", "map_seq<Int, Int>")] ∧
      calibrated.normal.idle = [] ∧ calibrated.normal.kept = [1, 2, 3, 4, 5] ∧ calibrated.normal.made = 8 := by
  decide

/-- Every declaration but the generic function stays, and the model is that of the source. -/
theorem calibratedRelated : ∃ f x stay made gen,
    Specializes pipeline.graph "calibrated_batch" calibrated.normal f x stay made gen ∧
      ∃ f', Selected calibrated.normal.graph "calibrated_batch" f' x := by
  rcases specializes_iff.mp calibratedNormal with ⟨plain, _⟩ | ⟨f, x, stay, made, gen, h⟩
  · have mixed : pipeline.graph.files.all plainFile = false := kernel_rfl%
    rw [mixed] at plain
    cases plain
  · exact ⟨f, x, stay, made, gen, h, settings h⟩

/-! ## What the generated functions compute

`apply?0` is the callback of `map_seq<Int, Int>`. It has one arm for each closure of the source, and an arm takes the
gain from the closure that the call site made. -/

def at_ (name : String) : Option Nat := place unclipped.normal.graph "" name

theorem places : ["apply?0", "apply?1", "apply?2", "fold?0", "map_seq<Int, Int>"].map at_ =
    [some 2, some 3, some 4, some 5, some 6] := kernel_rfl%

def times (a b : V) : Res V := apply (.arith .mul true 64) [a, b]
def plus (a b : V) : Res V := apply (.arith .add true 64) [a, b]

def callbackBody : Core := (bodyAt unclipped.program (some 2)).getD .unused
def withinBody : Core := (bodyAt unclipped.program (some 3)).getD .unused
def sumBody : Core := (bodyAt unclipped.program (some 4)).getD .unused

theorem callbackAt : nth unclipped.program.prog.funcs 2 = some callbackBody := kernel_rfl%
theorem withinAt : nth unclipped.program.prog.funcs 3 = some withinBody := kernel_rfl%
theorem sumAt : nth unclipped.program.prog.funcs 4 = some sumBody := kernel_rfl%
theorem foldAt : nth unclipped.program.prog.funcs 5 = some (foldCore 5 4) := kernel_rfl%
theorem mapAt :
    nth unclipped.program.prog.funcs 6 = some (.let_ (.var 1) (.let_ (.var 1) (mapCore 2))) := kernel_rfl%

/-- The body of `within_limits` has the terms of `all` and `fold`. -/
theorem withinLimitsAt : nth unclipped.program.prog.funcs 1 = some
    (.ite (.let_ (.op (.proj 0) [.var 0]) (.let_ (.lit (.con 0 [])) (allCore 3)))
      (.op (.rel .le) [.let_ (.op (.proj 0) [.var 0])
        (.call 5 [.var 0, .lit (.int 0), .op .len [.var 0], .lit (.int 0), .lit (.con 0 [])]), .lit (.int 30)])
      (.lit (.bool false))) := kernel_rfl%

/-- **Calibration without a clamp multiplies every reading by the gain that the closure holds**, in order, whatever
the readings and the gain are. An overflow is a fault of the whole. -/
theorem raw_map (xs : List V) (g : V) {m} (fuel : 14 ≤ m) :
    eval unclipped.program.prog m [.con 1 [g], .list xs] (.let_ (.var 1) (.let_ (.var 1) (mapCore 2))) =
      (maps (times · g) xs).bind fun ys => .ok (.list ys) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' fuel
  refine Eq.trans ?_ (map_core (p := unclipped.program.prog) (k := 2) (c := .con 1 [g]) (xs := xs)
    (env := [.con 1 [g], .list xs]) (M := 8) (m := n + 12) (g := (times · g)) callbackAt ?_ (by omega))
  · rfl
  · intro m big x _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' big
    rfl

/-- **The fold of `within_limits` is the sum from the left.** -/
theorem sum_fold (xs : List V) (few : xs.length < 2 ^ 63) (a : V) {m} (fuel : 2 * xs.length + 14 ≤ m) :
    eval unclipped.program.prog m [.con 0 [], a, .int (Int.ofNat xs.length), .int 0, .list xs] (foldCore 5 4) =
      folds plus a xs := by
  refine fold_core (M := 8) foldAt sumAt few ?_ a (by omega)
  intro m big a x _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' big
  rfl

/-- What `fn(v) { v >= 0 && v <= 10 }` gives. -/
def limits (v : V) : Res V :=
  onBool (apply (.rel .ge) [v, .int 0]) (fun _ => apply (.rel .le) [v, .int 10]) (fun _ => .ok (.bool false))
    .fault .gap

/-- **The quantifier of `within_limits` asks the readings in order**, and stops at the first one outside. -/
theorem all_within (xs env : List V) (few : xs.length ≤ budgetSet) {m} (fuel : 13 ≤ m) :
    eval unclipped.program.prog m (.con 0 [] :: .list xs :: env) (allCore 3) = quant true limits xs := by
  refine all_core (M := 8) withinAt few ?_ (by omega)
  intro m big x _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' big
  rfl

/-- The two closures share `map_seq<Int, Int>`. Which one runs, and with which gain, is in the value. -/
theorem shared :
    value unclipped.program (some 6) [.list [.int 1, .int 5, .int 9], .con 0 [.int 2]] =
        .ok (.list [.int 2, .int 10, .int 10]) ∧
      value unclipped.program (some 6) [.list [.int 1, .int 5, .int 9], .con 1 [.int 2]] =
        .ok (.list [.int 2, .int 10, .int 18]) ∧
      value unclipped.program (some 6) [.list [.int 1, .int 5, .int 9], .con 1 [.int 3]] =
        .ok (.list [.int 3, .int 15, .int 27]) := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

end F0.V11.SpecializeTargets
