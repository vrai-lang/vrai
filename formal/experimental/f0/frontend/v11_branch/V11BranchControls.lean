import V11BranchPlain
import V11BranchBounded

/-!
# Certificates and failures of branching time that the kernel refuses

Each changes one thing of a certificate that passes. The models are those of `controls/plain.spock`:

    Home -> Road, Home -> Ring, Ring -> Home, Road -> Road, Road -> Town, Town -> Town

`controls.py` compiles this, and has the controls that change the sources, the reader and the rules.
-/

namespace F0.V11.BranchControls
open BranchStatementV11 BranchHelp BranchPlain BranchBounded
set_option Elab.async false
set_option maxRecDepth 65536

def home : V := phase 0
def ringed : V := phase 1
def road_ : V := phase 2
def town : V := phase 3

/-- A map from entries in the order of the states. `treeOf` is `partial`, so the kernel cannot run it. -/
def chain {α} : List (V × α) → Map α
  | [] => .leaf
  | (v, a) :: rest => .node .leaf v a (chain rest)

def numbers (xs : List (V × Nat)) : Marks := .ranked (chain xs) .leaf

def without (i : Nat) : Marks → Marks
  | .ranked r m => .ranked (chain (r.toList.eraseIdx i)) m
  | m => m

/-- Every number becomes the one that `f` gives. -/
def renumber (f : V → Nat → Nat) : Marks → Marks
  | .ranked r m => .ranked (chain (r.toList.map fun (v, n) => (v, f v n))) m
  | m => m

/-! ## Numbers -/

def reach : Marks := marks% "plain_open_road.cert.json" "5.0"
def forcing : Marks := marks% "plain_no_ring.cert.json" "5.0"

/-- **A state that is missing makes the certificate wrong**: the states before it have a step to one without a number, or it
is the goal itself. -/
theorem missing : provesW road ⟨5, 0⟩ roadStates reach = true ∧
    ((List.range 4).all fun i => !provesW road ⟨5, 0⟩ roadStates (without i reach)) = true ∧
    provesW plainly ⟨5, 0⟩ plainlyStates forcing = true ∧
    ((List.range 3).all fun i => !provesW plainly ⟨5, 0⟩ plainlyStates (without i forcing)) = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Numbers that do not go down lead nowhere. A cycle gets no goal that way. -/
theorem level : provesW road ⟨5, 0⟩ roadStates (renumber (fun _ _ => 1) reach) = false ∧
    provesW lost ⟨5, 0⟩ lostStates (numbers [(home, 1), (ringed, 1), (road_, 1), (town, 1)]) = false ∧
    provesW ring ⟨5, 0⟩ ringStates (numbers [(home, 2), (ringed, 2), (road_, 1), (town, 0)]) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **A number at a state from which some run stays away is wrong**, although a goal can be reached from there. -/
theorem reach_is_not_force : provesW ring ⟨5, 0⟩ ringStates reach = false ∧
    ring.decided (ring.judged.headD ⟨⟨0, 0⟩, ⟨[], [], []⟩, .atom 0⟩) ringStates reach = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-- A dead end gets no number, also with a goal nowhere else. -/
theorem dead_has_none : provesW dead ⟨5, 0⟩ deadStates (numbers [(home, 1), (road_, 0)]) = false ∧
    provesW dead ⟨5, 0⟩ deadStates (numbers [(home, 2), (road_, 1)]) = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-- A certificate of another shape, of another request, or for a place without one. -/
theorem other_request : provesW road ⟨5, 0⟩ roadStates .leaf = false ∧
    provesW road ⟨5, 0⟩ roadStates (.two reach reach) = false ∧ provesW road ⟨5, 4⟩ roadStates reach = false ∧
    provesW road ⟨5, 9⟩ roadStates reach = false ∧ provesW road ⟨4, 0⟩ roadStates reach = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **No certificate proves a property that fails**, whatever its numbers are. -/
theorem never_proved (x : Marks) : provesW ring ⟨5, 0⟩ ringStates x = false ∧ provesW dead ⟨5, 0⟩ deadStates x = false ∧
    provesW one ⟨5, 0⟩ oneStates x = false :=
  ⟨refusesW ring_bound ((safeW_nil ring_bound).mpr (states% ring_bound ringStates)) kernel_rfl%
      (show clean _ _ _ = true from kernel_rfl%) ring_fails,
    refusesW dead_bound ((safeW_nil dead_bound).mpr (states% dead_bound deadStates)) kernel_rfl%
      (show clean _ _ _ = true from kernel_rfl%) dead_fails,
    refusesW one_bound ((safeW_nil one_bound).mpr (states% one_bound oneStates)) kernel_rfl%
      (show clean _ _ _ = true from kernel_rfl%) one_fails⟩

/-- And nothing shows that one fails which holds. -/
theorem never_refuted (x : Marks) (e : Failing) : failsW plainly ⟨5, 0⟩ plainlyStates x e = false :=
  acceptsW plainly_bound (states% plainly_bound plainlyStates) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    plainly_holds List.mem_cons_self

/-! ## A step that changes nothing -/

/-- **Waiting at Road is no run.** `next` has a step from Road to Road, and still each run reaches Town. A lasso that waits
there is a behavior of the model, and does not go on. Where nothing leaves Road the same lasso shows the failure. -/
theorem waiting : mem road_ (legal.steps plainly.base road_) = true ∧ plainly.older.older.fairly ⟨[home], road_, []⟩ = true ∧
    goesOn plainly.base ⟨[home], road_, []⟩ = false ∧ goesOn dead.base ⟨[home], road_, []⟩ = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **Town has a step to itself, and no next state.** A reader that counts that step would say that the property is true
there. -/
theorem no_next_town : mem town (legal.steps other.base town) = true ∧
    ((other.judged.headD ⟨⟨0, 0⟩, ⟨[], [], []⟩, .atom 0⟩).value other .leaf town) = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Every start -/

/-- **One start is not enough.** `possibly(home)` is true at Home, with a right certificate, and false at Town. -/
theorem each_start : one.base.starts = [home, town] ∧
    ((one.judged.headD ⟨⟨0, 0⟩, ⟨[], [], []⟩, .atom 0⟩).value one (marks% "plain_one_start_fails.cert.json" "5.0") home) = true ∧
    provesW one ⟨5, 0⟩ oneStates (marks% "plain_one_start_fails.cert.json" "5.0") = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## Failures that show nothing -/

def ringMarks : Marks := marks% "plain_not_inevitable.cert.json" "5.0"
def neverMarks : Marks := marks% "plain_not_always.cert.json" "5.0"
def lostMarks : Marks := marks% "plain_not_possible.cert.json" "5.0"

/-- A run must begin at a start, take steps of the model, go on, and never reach the goal. -/
theorem runs : failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[], home, [ringed]⟩) = true ∧
    failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[], ringed, [home]⟩) = false ∧
    failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[], home, []⟩) = false ∧
    failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[home], road_, []⟩) = false ∧
    failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[home, road_], town, []⟩) = false ∧
    failsW ring ⟨5, 0⟩ ringStates ringMarks (.run ⟨[], home, [road_]⟩) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A path must begin at a start, take steps of the model, and end where the formula is false. -/
theorem paths : failsW never ⟨5, 0⟩ neverStates neverMarks (.path [town, road_, home]) = true ∧
    failsW never ⟨5, 0⟩ neverStates neverMarks (.path [town, road_]) = false ∧
    failsW never ⟨5, 0⟩ neverStates neverMarks (.path [town, home]) = false ∧
    failsW never ⟨5, 0⟩ neverStates neverMarks (.path [road_, home]) = false ∧
    failsW never ⟨5, 0⟩ neverStates neverMarks (.path []) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A start must be one, and the formula false there. A run shows nothing about `possibly`. -/
theorem places : failsW lost ⟨5, 0⟩ lostStates lostMarks (.start home) = true ∧
    failsW lost ⟨5, 0⟩ lostStates lostMarks (.start road_) = false ∧
    failsW lost ⟨5, 0⟩ lostStates lostMarks (.run ⟨[], home, [ringed]⟩) = false ∧
    failsW lost ⟨5, 0⟩ lostStates lostMarks (.path [town, road_, home]) = false ∧
    failsW one ⟨5, 0⟩ oneStates (marks% "plain_one_start_fails.cert.json" "5.0") (.start home) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **A failure needs a right certificate too.** A number at Town, which is not Lost, spoils it. -/
theorem wrong_numbers : failsW lost ⟨5, 0⟩ lostStates (numbers [(town, 0)]) (.start home) = false ∧
    failsW never ⟨5, 0⟩ neverStates .leaf (.path [town, road_, home]) = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Within a bound

The models of `controls/bounded.spock`: the same places, and two changes lead from Home to Town. -/

/-- **With a bound a number must be exact.** One that is too high still goes down on the way, which is all that is asked of it
without a bound. -/
theorem exact_ : provesW near ⟨3, 0⟩ nearStates (marks% "bounded_bounded.cert.json" "3.0") = true ∧
    provesW near ⟨3, 0⟩ nearStates (renumber (fun _ n => n + 1) (marks% "bounded_bounded.cert.json" "3.0")) = false ∧
    provesW near ⟨3, 1⟩ nearStates (renumber (fun _ n => 2 * n) (marks% "bounded_bounded.cert.json" "3.1")) = false ∧
    provesW road ⟨5, 0⟩ roadStates (renumber (fun _ n => 2 * n) reach) = true ∧
    provesW straight ⟨3, 0⟩ straightStates (marks% "bounded_straight.cert.json" "3.0") = true ∧
    provesW straight ⟨3, 0⟩ straightStates (renumber (fun _ n => 2 * n) (marks% "bounded_straight.cert.json" "3.0")) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def slowMarks : Marks := marks% "bounded_too_slow.cert.json" "3.0"

/-- For a bounded `inevitably` the state changes at each step of the path, and as often as the bound at least. Waiting at Road
is no change. -/
theorem slow_paths : failsW slow ⟨3, 0⟩ slowStates slowMarks (.path [road_, home]) = true ∧
    failsW slow ⟨3, 0⟩ slowStates slowMarks (.path [home]) = false ∧
    failsW slow ⟨3, 0⟩ slowStates slowMarks (.path [road_, road_, home]) = false ∧
    failsW slow ⟨3, 0⟩ slowStates slowMarks (.path [town, road_, home]) = false ∧
    failsW slow ⟨3, 0⟩ slowStates slowMarks (.run ⟨[home], road_, []⟩) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- For a bounded `always_branch` a path with more steps than the bound shows nothing. -/
theorem away_paths : failsW away ⟨3, 0⟩ awayStates (marks% "bounded_not_away_for_two.cert.json" "3.0")
      (.path [town, road_, home]) = true ∧
    failsW away ⟨3, 0⟩ awayStates (marks% "bounded_not_away_for_two.cert.json" "3.0") (.path [town, road_, road_, home]) = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## What stays as it was -/

/-- The older readers judge none of these properties, so no older verdict is about them. -/
theorem older_silent : road.older.judged.length = 0 ∧ road.older.older.judged.length = 0 ∧
    (∀ scope ks ps, ⟨5, 0⟩ ∈ ps → ¬ SafeP BranchPlain.plain "open_road" scope ks ps) ∧
    ∀ scope l, ¬ ViolationP BranchPlain.plain "open_road" scope ⟨5, 0⟩ l :=
  ⟨kernel_rfl%, kernel_rfl%, untimely (boundP_of_boundW road_bound).1 (by decide +kernel)⟩

def listsExpect (g : Surface.Graph) (m : String) (i : Nat) : Bool :=
  match prepare g m with
  | .ok (p, _) => decide (("expect", i) ∈ StepStatementV11.uncovered p)
  | .error _ => false

theorem lists_expect : listsExpect BranchPlain.plain "not_inevitable" 6 = true := kernel_rfl%

/-- **No claim about `not_inevitable` covers its `expect`**, whatever its outcome is. So none is `Full`. -/
theorem expect_stays {scope ks ps rs pending asked ts bs out}
    (h : Claim BranchPlain.plain "not_inevitable" scope ks ps rs pending asked ts bs out) :
    ("expect", 6) ∈ scope.omitted := by
  obtain ⟨plan, fs, d, _⟩ := h
  refine expect_retained d ?_
  have := lists_expect
  unfold listsExpect at this
  rw [d.below.below.prepared] at this
  exact of_decide_eq_true this

/-- No claim says that a property holds which another one refutes. -/
theorem ring_never_holds {scope ks ps rs pending asked ts bs hs ls ns} (mem : ⟨5, 0⟩ ∈ ns) :
    ¬ Claim BranchPlain.plain "not_inevitable" scope ks ps rs pending asked ts bs (.holds hs ls ns) :=
  fun h => claim_exclusive h mem ring_claim

end F0.V11.BranchControls
