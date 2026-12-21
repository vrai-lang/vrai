import B1ViolationRows
import B1ReplayKernel
import ActionExports

namespace B1.V1.Violation.Export
open F0029 RustSearch Receiver Actions.Exports
open B1.Controls (t_die_hard)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 120

def ir := t_die_hard.1
def rows := t_die_hard.2
def tr := (coreRows ir rows).reverse
def k := (Machine.produce (graph .jugs) (cmd .jugs).model).get (by rfl')
def why := Finite.Failure.invariant 0 1 "State" "not_solved"

-- The real export in engine order. Test all seven positions and both
-- representations, independently of production and of endpoint diagnosis.
def values : List (Int × Int) := [(0,0),(5,0),(2,3),(2,0),(0,2),(5,2),(4,3)]
def raw (v : Int × Int) := SpockIR.Val.struct 0 [.int v.1,.int v.2]
def src (v : Int × Int) :=
  SourceSem.Val.record "State" ["big","small"] (.ofList [.int v.1,.int v.2])

private def fields (v : Int × Int) : State (cols .jugs) := fun i =>
  let n := if i.val = 0 then v.1 else v.2
  (.int n,.int n)

private theorem link (v : Int × Int) : RowLink (original .jugs) ir (raw v) := by
  refine ⟨fields v,?_,by rfl',by rfl'⟩
  intro i
  have lt : i.val < 2 := i.isLt
  have one : i.val = 0 ∨ i.val = 1 := by omega
  rcases one with z | o
  · have eq : i = ⟨0,by change 0 < 2; decide⟩ := Fin.ext z
    rw [eq]; exact .int _
  · have eq : i = ⟨1,by change 1 < 2; decide⟩ := Fin.ext o
    rw [eq]; exact .int _

theorem dieHard :
    Machine.produce (graph .jugs) (cmd .jugs).model = some k ∧
    rows = values.map raw ∧ rows.length = 7 ∧ sourceRows ir rows = some (values.map src) ∧
    Finite.accepts k (.failure why tr) = true ∧
    Exact (original .jugs) (candidate .jugs) (cmd .jugs) k 0 1 "State" "not_solved" tr
      (values.map src) ∧
    SourceSem.checkReported (graph .jugs) (cmd .jugs).model (values.map src) (.predicateFalse 1) = true := by
  have written : rows = values.map raw := by rfl'
  have read : sourceRows ir rows = some (values.map src) := by rfl'
  have ok : Finite.accepts k (.failure why tr) = true := by rfl'
  have each : ∀ x ∈ rows, RowLink (original .jugs) ir x := by
    rw [written]
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact link v
  have e := captured (formed .jugs).1 (formed .jugs).2 ok each read
  exact ⟨by rfl',written,rfl,read,ok,e,e.engine.mpr (by rfl')⟩

theorem altered :
    Finite.accepts k (.failure why tr.reverse) = false ∧
    Finite.accepts k (.failure (.invariant 1 1 "State" "not_solved") tr) = false ∧
    Finite.accepts k (.failure (.invariant 0 0 "State" "not_solved") tr) = false ∧
    ¬ Projects (cols .jugs) (original .jugs).state.name.text tr (values.map src).reverse := by
  refine ⟨by rfl',by rfl',by rfl',?_⟩
  intro wrong
  have eq := dieHard.2.2.2.2.2.1.identity.unique wrong
  exact (by decide +kernel : values.map src ≠ (values.map src).reverse) eq

#print axioms dieHard
#print axioms altered
end B1.V1.Violation.Export
