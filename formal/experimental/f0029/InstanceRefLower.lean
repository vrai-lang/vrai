import InstanceRefCase
import InstanceRefAssume

namespace F0029.Instance.Case
open _root_.Surface Schedule
open Family.Decl (slot)
open Pipeline.Surface.Tr (refFn)
set_option maxRecDepth 32768
set_option maxHeartbeats 650000
set_option Elab.async false

-- Only the declaration recorded on the right changes. Rebuild the same
-- ordered log so the type table, caller and source spans stay intact.
def redirect : Notes :=
  ⟨comparison.pos,.bool,none⟩ ::
  ⟨comparison.right.pos,operand,some (comparison.right.path,.const comparison.left.name.text)⟩ ::
  comparison.before operand proof.after

def callerState (ws : Notes) := output pendingValues ws

theorem view (ws : Notes) : Collection.View (callerState ws) ws :=
  ⟨plainView.ordinary,freshLog.read ws⟩

theorem select {ws : Notes}
    (plain : (names ws).lookup (slot firstTest.pathSpan) = none) :
    refFn (callerState ws) firstTest.expr = .ok (firstCaller.2,0,firstTest.id.text) := by
  apply Ref.selected
  · exact (recordedNames freshLog.res ws _).trans plain
  · change pendingValues.fnDefs.get? firstTest.id.text = _
    unfold pendingValues
    rw [Schedule.frame]
    exact (assigned.built.exact _).2.trans (by kernel_rfl)

def requested (x : Ref.Use) := requests.find? (fun i => i.key == x.name.text)

-- Propose syntax only. Ref.read checks the value and unit in the actual
-- production table and ties its key to the recorded path resolution.
elab "leftRequest%" : term => return Lean.toExpr ((requested comparison.left).get (by kernel_rfl))
elab "rightRequest%" : term => return Lean.toExpr ((requested comparison.right).get (by kernel_rfl))
def leftInput : Input := leftRequest%
def rightInput : Input := rightRequest%

macro "readMap " ws:term " from " i:term : tactic => `(tactic|
  (refine Ref.read (key := ($i).key) (e := ($i).value)
      (decl := (constants.reverse.lookup ($i).key).get (by kernel_rfl))
      (id := carrier)
      (view $ws) (by kernel_rfl) ((valueTable.lookup ($i).key).trans (by kernel_rfl))
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_
   refine Collection.map (view $ws) (by kernel_rfl) ?_
   repeat' first
     | exact Collection.endMap
     | refine Collection.entry ?_ ?_ ?_ ?_
     | exact Collection.number (view $ws) (by kernel_rfl)
     | exact Collection.label (view $ws) (by kernel_rfl) (by kernel_rfl)
     | (intro Φ Γ; kernel_rfl)))

private theorem evaluated {ws : Notes} (plain : (names ws).lookup (slot firstTest.pathSpan) = none)
    (l : Ref.Reads (callerState ws) 19 comparison.left (.map .atom .int))
    (r : Ref.Reads (callerState ws) 19 comparison.right (.map .atom .int))
    {b : Bool} (value : Collection.eval
      (Ref.compareMaps comparison.op l.code r.code .empty (fun _ => none)).e = .ok (.bool b)) :
    Ref.answer (callerState ws) firstTest = .ok (.ok (.bool b)) := by
  have tr := Ref.run (a := comparison) (view ws) (select plain)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ready.eq l r
  rw [Ref.answer,tr]
  exact congrArg Except.ok value

theorem intact : Ref.answer compared firstTest = .ok (.ok (.bool true)) := by
  let l : Ref.Reads compared 19 comparison.left (.map .atom .int) := by
    readMap comparisonNotes from leftInput
  let r : Ref.Reads compared 19 comparison.right (.map .atom .int) := by
    readMap comparisonNotes from rightInput
  exact evaluated (ws := comparisonNotes) (by kernel_rfl) l r (by kernel_rfl)

theorem redirected : Ref.answer (callerState redirect) firstTest = .ok (.ok (.bool false)) := by
  let l : Ref.Reads (callerState redirect) 19 comparison.left (.map .atom .int) := by
    readMap redirect from leftInput
  let r : Ref.Reads (callerState redirect) 19 comparison.right (.map .atom .int) := by
    readMap redirect from leftInput
  exact evaluated (ws := redirect) (by kernel_rfl) l r (by kernel_rfl)

#print axioms intact
#print axioms redirected
run_cmd Induction.audit ``intact
run_cmd Induction.audit ``redirected
end F0029.Instance.Case
