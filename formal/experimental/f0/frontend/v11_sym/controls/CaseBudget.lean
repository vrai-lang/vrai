import Probe

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

-- Each Boolean must be decided. One hypothesis can make the first child impossible.
private def decided (c : Cube) : Sx Bool :=
  if (c.value 0).isSome then .ok true else .need (.split 0)

def main : IO Unit := do
  let c : Context := ⟨⟨.full, ⟨[], [], []⟩, 0, [], .bool, false, false, none, []⟩, []⟩
  let cube : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let h : Hint := { shape := .cell 0, cube, q := c.base.prog, preds := [] }
  let j ← Probe.jobOf c h {} {} "step"
  let both : Ctx := ⟨cube, []⟩
  let one := both.assume ⟨.model, budget, [.cell 0], .var 0, true⟩
  for (x, cost) in [(both, 3), (one, 2)] do
    for n in List.range (cost + 1) do
      match ← (casesUpTo n decided x).run j with
      | none => if n == cost then throw (.userError s!"refused at the exact budget {cost}")
      | some t =>
        if n < cost then throw (.userError s!"accepted at {n} instead of {cost}")
        unless Case.check j.T (fun y _ => (y.cube.value 0).isSome) deep x t do
          throw (.userError "the certificate does not decide every live leaf")
  let some t ← (casesUpTo 2 decided one (prune := true)).run j | throw (.userError "pruning failed")
  let [y] := leavesOf j.T one t | throw (.userError "expected exactly one possible value")
  let some (.bool true) := y.cube.value 0 | throw (.userError "kept the impossible value")
  IO.println "case budgets and pruned values passed"
