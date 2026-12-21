import F0Graph
import B1Work

/- Separate cost control. B1Work is used verbatim from b77330cc7.
   Use the same ordinary checker and reduction strategy for both inputs. -/
namespace F0
open B1Feas Surface Surface.Check

def accepted (g : Graph) : Bool := (checkModel g "probe" false).toOption.isSome

#eval do
  for (shape : Shape) in [Shape.direct, .methods] do
    let expected : List (String × List String) := match shape with
      | .direct => []
      | .methods => [("State::next", ["State::reset", "State::advance"])]
    for which in [Scenario.bounded, .weak, .overflow] do
      match checkModel (graph shape which) "probe" false with
      | .error d => throw (IO.userError d.msg)
      | .ok s =>
        unless s.refs.toList == expected && s.stepped.toList == expected do
          throw (IO.userError s!"unexpected references {s.refs.toList}, steps {s.stepped.toList}")
    IO.println s!"ordinary references {expected}"

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 240
attribute [local cbv_opaque] String.hash Std.HashMap.toList markRecursion
theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  callExprAt.eq_def actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

theorem mark (s : St) (h : Clear s.refs) : Check.markRecursion s = .ok ((),s) :=
  worklist s h

-- The empty-reference premise used in B0 holds on the inline input.
#time theorem direct_checked : accepted (graph .direct) = true := by
  conv => cbv
  have empty (s : St) (h : s.refs = {}) : Check.markRecursion s = .ok ((),s) := by
    apply mark
    rw [h]
    intro a
    simp only [Std.HashMap.getD_empty]
    rfl
  rw [empty _ (by rfl)]
  rfl

-- Use B1Ordinary's split on concrete insertion keys. No hash reduction.
#time theorem methods_checked : accepted (graph .methods) = true := by
  conv => cbv
  rw [mark _ (by
    dsimp only
    intro a
    simp only [Std.HashMap.getD_insert, Std.HashMap.getD_emptyWithCapacity, beq_iff_eq]
    repeat' first | rfl | (subst a; decide +kernel) | split)]
  rfl

#print axioms direct_checked
#print axioms methods_checked
end F0
