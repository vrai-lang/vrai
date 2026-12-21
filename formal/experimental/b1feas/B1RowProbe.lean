import FeasRows
import B1Equiv
namespace B1Feas.Rows

def normalized : Profile where
  test ir m := compareIR ir m 32
  transfer h := (comparison h).2.2

theorem fromComparison {ir m} (h : compareIR ir m 32 = true) :
    Compared normalized ir m ∧
    ∃ c l, Pipeline.Lowering.mkCx ir = some c ∧
      Pipeline.Lowering.liftModel c Pipeline.Lowering.liftFuel = some l ∧ ModelEquiv l m := by
  obtain ⟨order,⟨c,l,cx,lift,agree,_⟩,_⟩ := comparison h
  exact ⟨⟨order,h⟩,c,l,cx,lift,agree⟩

end B1Feas.Rows
