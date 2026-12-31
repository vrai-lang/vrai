import OrbitLoop

namespace F0.V11.OrbitLoop.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def node (i : Nat) : V := .con i []
def seen (xs : List V) : V := .con 0 [.list xs]
def shape : Shape := .con [[.set .atom]]
def a := seen [node 0]
def b := seen [node 1]
def c := seen [node 2]
def swap : List Nat := [1, 0]
def rotate : List Nat := [1, 2, 0]

def model (starts : List V) (step : Act) : Program :=
  ⟨.full, ⟨[], [step], []⟩, 0, [], .tuple [.set .never], false, false, none, starts⟩

-- Every singleton can move to every other singleton. With three atoms
-- this keeps all permutations legal, even though the witness uses a rotation.
def switchTo (v : V) : Act :=
  .require (.op .ne [.var 0, .lit v]) (.ret (.lit v))

def alternator := model [a, b] (.arms [switchTo a, switchTo b])
def triangle := model [a, b, c] (.arms [switchTo a, switchTo b, switchTo c])

-- One group edge closes modulo the swap. There is no concrete a → a.
theorem false_closure :
    shape.ren (act swap) a = b ∧ alternator.edges a = [b] ∧
    mem a (alternator.edges a) = false := by
  decide +kernel

theorem twice_back :
    shape.ren (act swap) b = a ∧ alternator.edges b = [a] ∧
    mem b (alternator.edges a) = true := by
  decide +kernel

theorem third_copy :
    shape.ren (act rotate) a = b ∧ shape.ren (act rotate) b = c ∧
    shape.ren (act rotate) c = a ∧ c ≠ a ∧
    mem b (triangle.edges a) = true ∧ mem c (triangle.edges b) = true ∧
    mem a (triangle.edges c) = true := by
  decide +kernel

def startA : Loop V := ⟨[], a, []⟩
def alternating : Loop V := ⟨[], a, [b]⟩
def field : Core := .op (.proj 0) [.var 0]
def gf (body : Core) : JudgedT :=
  ⟨⟨0, 0⟩, ⟨[body], [], []⟩, .always (.eventually (.atom 0))⟩
def emptyGoal := gf (.op .isEmpty [field])

-- Exercise the transport theorem with a proof of the actual hypothesis.
theorem alternating_symmetric : Symmetric alternator 2 shape := by
  have classify : ∀ v ∈ alternator.starts, v = a ∨ v = b := by
    intro v m
    change v ∈ [a, b] at m
    rwa [List.mem_cons, List.mem_singleton] at m
  have vertices : ∀ v, Reached alternator v → v ∈ alternator.starts := by
    intro v r
    induction r with
    | start m => exact m
    | step _ edge ih =>
      rcases classify _ ih with rfl | rfl
      · rw [false_closure.2.1, List.mem_singleton] at edge
        rw [edge]
        decide +kernel
      · rw [twice_back.2.1, List.mem_singleton] at edge
        rw [edge]
        decide +kernel
  have image : ∀ σ, σ.Perm (List.range 2) → ∀ v ∈ alternator.starts,
      shape.ren (act σ) v ∈ alternator.starts ∧
      alternator.edges (shape.ren (act σ) v) = (alternator.edges v).map (shape.ren (act σ)) ∧
      alternator.diagnostic (shape.ren (act σ) v) = alternator.diagnostic v := by
    intro σ perm v m
    have choices := mem_perms.mpr perm
    have enumeration : perms 2 = [[0, 1], [1, 0]] := by decide +kernel
    rw [enumeration, List.mem_cons, List.mem_singleton] at choices
    rcases choices with rfl | rfl <;> rcases classify v m with rfl | rfl <;> decide +kernel
  refine ⟨?_, fun σ q v m => (image σ q v m).1,
    fun σ q v r => .start (image σ q v (vertices v r)).1, ?_,
    fun σ q v r => (image σ q v (vertices v r)).2.2⟩
  · intro v r
    rcases classify v (vertices v r) with rfl | rfl <;> decide +kernel
  · intro σ q v r w
    rw [(image σ q v (vertices v r)).2.1]
    exact List.mem_map

theorem swap_closes :
    leg alternator a (expand shape swap startA 1).tail a = true :=
  closes (l := startA) (σ := swap) (k := 1) alternating_symmetric (by decide +kernel)

theorem swap_lift :
    check alternator 2 shape emptyGoal 0 swap startA 2 = some alternating := by
  decide +kernel

theorem concrete_swap : Concrete alternator 2 shape emptyGoal 0 alternating :=
  check_sound swap_lift

theorem wrong_period :
    leg alternator a [] (shape.ren (act swap) a) = true ∧
    check alternator 2 shape emptyGoal 0 swap startA 1 = none ∧
    check alternator 2 shape emptyGoal 0 swap startA 0 = none := by
  decide +kernel

theorem three_cycle :
    check triangle 3 shape emptyGoal 0 rotate startA 2 = none ∧
    check triangle 3 shape emptyGoal 0 rotate startA 3 = some ⟨[], a, [b, c]⟩ := by
  decide +kernel

-- A two-edge segment also renames its interior, in the original order.
theorem interior :
    check triangle 3 shape emptyGoal 0 rotate ⟨[], a, [c]⟩ 3 =
      some ⟨[], a, [c, b, a, c, b]⟩ := by
  decide +kernel

theorem non_permutation :
    shape.ren (act [1, 1]) a = b ∧ leg alternator a [] b = true ∧
    check alternator 2 shape emptyGoal 0 [1, 1] startA 2 = none := by
  decide +kernel

theorem closing_edge_required :
    mem b (alternator.edges a) = true ∧ mem b (alternator.edges b) = false ∧
    check alternator 2 shape emptyGoal 0 swap alternating 2 = none := by
  decide +kernel

-- The first edge exists but this program does not carry it to b → a.
-- Independent replay catches a caller lacking the symmetry evidence.
def cut := model [a, b] (switchTo b)

theorem missing_return :
    segment cut 2 shape swap startA 1 = true ∧
    check cut 2 shape emptyGoal 0 swap startA 2 = none := by
  decide +kernel

def onlyB := gf (.op .eq [.var 0, .lit b])

theorem renamed_goal :
    alternator.diagnostic a = .ok none ∧ alternator.diagnostic b = .ok none ∧
    onlyB.truth 0 a = .ok false ∧ onlyB.truth 0 b = .ok true ∧
    check alternator 2 shape onlyB 0 swap startA 2 = none := by
  decide +kernel

def onB (body : Core) := gf (.ite (.op .eq [.var 0, .lit b]) body (.lit (.bool false)))
def faultGoal := onB (.op .head [.lit (.list [])])
def gapGoal := onB (.lit (.int 0))

theorem goal_fault :
    faultGoal.truth 0 b = .fault ∧ check alternator 2 shape faultGoal 0 swap startA 2 = none := by
  decide +kernel

theorem goal_gap :
    gapGoal.truth 0 a = .ok false ∧ check alternator 2 shape gapGoal 0 swap startA 2 = none := by
  decide +kernel

-- A real return edge does not excuse a diagnostic on the renamed copy.
def dirty : Program := { alternator with
  prog := { alternator.prog with funcs := [.op .ne [.var 0, .lit b]] }
  invariants := [0] }

theorem renamed_diagnostic :
    segment dirty 2 shape swap startA 1 = true ∧ mem a (dirty.edges b) = true ∧
    dirty.diagnostic b = .ok (some (.predicateFalse 0)) ∧
    check dirty 2 shape emptyGoal 0 swap startA 2 = none := by
  decide +kernel

theorem wrong_formula :
    check alternator 2 shape { emptyGoal with form := .eventually (.atom 0) }
      0 swap startA 2 = none := by
  decide +kernel

def isolated := model [seen []] (.require (.op .ne [.var 0, .lit (seen [])])
  (.arms [switchTo a, switchTo b]))

theorem unreachable_stem :
    isolated.edges (seen []) = [] ∧ leg isolated b [a] b = true ∧
    check isolated 2 shape emptyGoal 0 swap ⟨[b], a, []⟩ 2 = none := by
  decide +kernel

theorem disconnected_stem :
    mem (seen []) isolated.starts = true ∧
    check isolated 2 shape emptyGoal 0 swap ⟨[seen []], a, []⟩ 2 = none := by
  decide +kernel

-- Core counterparts of ci/language_pairs/first/symmetric.spock.
-- In the body of any, variable 0 is the chosen node and 1 is self.
def chooseNode (body : Core) := model [seen []]
  (.any (.lit (.list [node 0, node 1])) (.ret (.con 0 [body])))
def single := chooseNode (.list [.var 0])
def accumulate := chooseNode (.op .union [.op (.proj 0) [.var 1], .list [.var 0]])
def small := gf (.op (.rel .le) [.op .len [field], .lit (.int 1)])
def both := seen [node 0, node 1]
def full : Loop V := ⟨[seen [], a], both, []⟩

theorem single_small :
    segment single 2 shape swap ⟨[seen []], a, []⟩ 1 = true ∧
    small.truth 0 a = .ok true ∧ small.truth 0 b = .ok true ∧
    check single 2 shape small 0 swap ⟨[seen []], a, []⟩ 2 = none := by
  decide +kernel

theorem accumulated :
    small.truth 0 a = .ok true ∧ small.truth 0 both = .ok false ∧
    shape.ren (act swap) both = both ∧
    check accumulate 2 shape small 0 swap full 2 = some ⟨[seen [], a], both, [both]⟩ := by
  decide +kernel

def stemFault := gf (.ite (.op .isEmpty [field]) (.op .head [field]) (.lit (.bool false)))

theorem undefined_stem :
    stemFault.truth 0 (seen []) = .fault ∧ stemFault.truth 0 both = .ok false ∧
    check accumulate 2 shape stemFault 0 swap full 2 = none := by
  decide +kernel

-- Fixing this particular set is weaker than returning the whole permutation.
theorem fixed_set_shortcut :
    replay accumulate 2 shape small 0 full = true ∧
    check accumulate 2 shape small 0 swap full 1 = none := by
  decide +kernel

theorem wrong_shape :
    check accumulate 2 (.con [[.atom]]) small 0 swap full 2 = none := by
  decide +kernel

end F0.V11.OrbitLoop.Controls
