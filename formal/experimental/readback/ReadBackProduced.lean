import ReadBackEvidence
import ReadBackIdentity
namespace F0029.RustSearch.ReadBack.Tests
open Keyed Pipeline
set_option maxRecDepth 32768
set_option Elab.async false
set_option maxHeartbeats 12000000

def tailCore := (Keyed.produce tail.graph tail.id.model).get (by decide +kernel)
def zeroCore := (Keyed.produce zero.graph zero.id.model).get (by decide +kernel)

/-- One source selection shared with the independent admission. Neither
    the production translation nor the Rust IR is a projection input. -/
def Produced {p : Packet} (a : Admission p) (e : Keyed.Evidence p.graph p.id.model) : Prop :=
  Keyed.produce p.graph p.id.model = some e ∧ e.layout = a.layout ∧
    e.core.model.Typed e.core.source.plan.state.core

theorem produced {p : Packet} (a : Admission p) (e : Keyed.Evidence p.graph p.id.model) :
    Produced a e :=
  ⟨e.complete, Option.some.inj (e.selected.symm.trans a.selected), e.core.typed⟩

theorem tailProduced : Produced tailInput.admitted tailCore := produced _ _
theorem zeroProduced : Produced zeroInput.admitted zeroCore := produced _ _

/-- Discriminate actual handler bodies on the first edge. This is a
    regression limited to one step. -/
def startsWith {g m} (e : Keyed.Evidence g m) (p : Packet) : Option Bool := do
  let a :: b :: _ := coreRows p.program (raw p.answer) | none
  let M := e.core.model
  guard (M.evA (fun _ => none) M.init == ([a],false))
  let (after,err) := M.evA (Model.env a) M.next
  guard (!err)
  return after.contains b

theorem firstEdge :
    startsWith tailCore tail = some true ∧ startsWith zeroCore zero = some true ∧
    startsWith tailCore zero = some false ∧ startsWith zeroCore tail = some false := by
  decide +kernel

end F0029.RustSearch.ReadBack.Tests
