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
  -- A satisfied source clause still occupies a slot. Reusing the refutation
  -- with an extra local guard must still name the clause that excludes false.
  let trivial : Hyp := ⟨.model, budget, [], .lit (.bool true), true⟩
  let src := one.assume trivial
  let checks := SourceChecks.mk src.hyps.length (src.hyps.map (sourceTest j.T cube)) (← IO.mkRef {})
  for x in [src, src.assume trivial] do
    let some tree ← (casesUpTo 2 decided x (prune := true)).run { j with checks := some checks }
      | throw (.userError "source clause failed to prune at the exact budget")
    unless Case.check j.T (fun y _ => y.cube.value 0 matches some (.bool true)) deep x tree do
      throw (.userError "the source refutation did not replay with its local guards")
  -- The call and two bindings leave a symbolic cell, decided only in the
  -- children. With one less fuel the final variable cannot refute either child.
  let body := Core.let_ (.lit (.bool false)) (.let_ (.var 1) (.var 0))
  let j := { j with h := { h with q := { h.q with funcs := [body] } } }
  for (fuel, live) in [(4, 1), (3, 2)] do
    let x := both.assume ⟨.hint, fuel, [.cell 0], .call 0 [.var 0], true⟩
    let checks := SourceChecks.mk 1 (x.hyps.map (sourceTest j.T cube)) (← IO.mkRef {})
    let some tree ← (casesUpTo 3 decided x (prune := true)).run { j with checks := some checks }
      | throw (.userError "could not decide the wrapped cell")
    unless (leavesOf j.T x tree).length == live && Case.check j.T (fun _ _ => true) deep x tree do
      throw (.userError s!"wrong source refutation at fuel {fuel}")
  IO.println "case budgets and pruned values passed"
