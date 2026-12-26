import Probe

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

private def check (j : Job) (x : Ctx) (limit : Nat) (expected : List (Bool × Bool × Bool)) : IO Unit := do
  let seen ← IO.mkRef []
  let _ ← (assignments (← IO.mkRef limit) x fun value => do
    let (.bool a, .bool b, .bool c) := (value 0, value 1, value 2)
      | throw (.userError "expected three Boolean cells")
    seen.modify ((a, b, c) :: ·)
    return false).run j
  let got := (← seen.get).reverse
  unless got == expected do
    throw (.userError s!"at budget {limit}, expected {expected}, got {got}")

def main : IO Unit := do
  let c : Context := ⟨⟨.full, ⟨[], [], []⟩, 0, [], .bool, false, false, none, []⟩, []⟩
  let cube : Cube := ⟨List.replicate 3 (.fin [.bool false, .bool true]), []⟩
  let h : Hint := { shape := .list [.cell 0, .cell 1, .cell 2], cube, q := c.base.prog, preds := [] }
  let j ← Probe.jobOf c h {} {} "step"
  let cell := fun i b => Hyp.mk .model budget [.cell i] (.var 0) b
  let x : Ctx := ⟨cube, [cell 0 true, cell 1 false]⟩
  check j x 4 []
  check j x 5 [(true, false, false)]
  check j x 20 [(true, false, false), (true, false, true)]
  check j (x.assume (cell 0 false)) 20 []
  check j (x.assume ⟨.model, budget, [], .choose (.list []) (.lit (.bool true)), true⟩) 20 []
  check j { x with cube := cube.know ⟨1, []⟩ } 20 []
  IO.println "bounded diagnostic assignments passed"
