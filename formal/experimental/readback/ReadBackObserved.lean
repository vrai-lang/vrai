import ReadBackAudit
import ReadBackBound
import ReadBackObserve

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline Pipeline.Lowering

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 40

def good : Views tail := ⟨tailInput.admitted,tailCore,TailTranslation.candidate⟩
def bad : Views zero := ⟨zeroInput.admitted,zeroCore,ZeroTranslation.candidate⟩

theorem beginnings : good.Init ∧ bad.Init := by decide +kernel

theorem allTail :
    good.pairs.all (fun (x,y) => good.check x y true) = true := by decide +kernel

theorem bothZero :
    bad.pairs.map (fun (x,y) => (bad.check x y true,bad.check x y false)) =
      [(true,false),(false,true)] := by decide +kernel

/-- Both handlers have the same erased start. Changing only the
    translated action's model is detected before reading the next row. -/
theorem sameStart :
    bk tail.program good.a.first = bk zero.program bad.a.first ∧
    ({good with prod := bad.prod}).Init ∧ ({bad with prod := good.prod}).Init := by
  decide +kernel

theorem incompatibleSteps :
    ({good with prod := bad.prod}).check good.a.first good.a.initial true = false ∧
    ({bad with prod := good.prod}).check bad.a.first bad.a.initial true = false := by
  decide +kernel

/-- Keep both tagged candidates but reverse their order. A set-based
    comparison accepts the permutation. The independent action does not. -/
theorem orderMatters :
    let us := good.outputs good.a.first
    let vs := good.images good.a.first
    us.length = 2 ∧ us.reverse ≠ us ∧
    readRows tail good.a.layout good.a.tags us.reverse = some vs.reverse ∧
    SourceSem.step good.a.ctx good.a.initial ≠ .done vs.reverse false ∧
    good.e.core.source.successors (bk tail.program good.a.first) ≠
      (coreRows tail.program us.reverse,false) := by
  decide +kernel

run_cmd do
  audit [``orderLoss, ``ordered, ``Views.initial, ``Views.check_iff, ``Views.unpack, ``beginnings,
    ``allTail, ``bothZero, ``sameStart, ``incompatibleSteps, ``orderMatters]
  IO.println "PASS ordered read-back observations only, no issuance"

end F0029.RustSearch.ReadBack.Tests
