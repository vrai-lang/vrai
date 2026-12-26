import Probe

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

-- Each Boolean must be decided. One hypothesis can make the first child impossible.
private def decided (c : Cube) : Sx Bool :=
  if (c.value 0).isSome then .ok true else .need (.split 0)

-- Each split leaves one live child. Once the second split ties the first,
-- the rest of that split cannot improve the choice.
private def alternatives (j : Job) : IO Unit := do
  let cube : Cube := ⟨List.replicate 2 (.fin [.bool false, .bool true]), []⟩
  let cell := fun i b => Hyp.mk .model budget [.cell i] (.var 0) b
  let x : Ctx := ⟨cube, [cell 0 true, cell 1 false]⟩
  if (← (refute (← IO.mkRef 3) x).run j).isSome then
    throw (.userError "refuted a state with a live choice")
  -- A local assumption can refute the live child. Removing the assumption
  -- must invalidate that refutation.
  let blocked := x.assume (cell 0 false)
  let some t ← (refute (← IO.mkRef 1) blocked).run { j with phase := "own" }
    | throw (.userError "missed the contradiction under a local assumption")
  unless Case.check j.T (fun _ _ => false) deep blocked t do
    throw (.userError "the refutation did not replay under the local assumption")
  if Case.check j.T (fun _ _ => false) deep x t then
    throw (.userError "the refutation survived removing its assumption")

-- After its first child the wider split ties on live children, but it wins
-- if both remaining children close. Its certificate must include all three.
private def wider (j : Job) : IO Unit := do
  let cube : Cube := ⟨[.fin [.bool false, .bool true], .fin [.int 0, .int 1, .int 2]], []⟩
  let zero := Core.op .eq [.var 1, .lit (.int 0)]
  let claim := fun e b => Hyp.mk .model budget [.cell 0, .cell 1] e b
  let x : Ctx := ⟨cube, [claim (.var 0) true, claim zero true, claim (.ite (.var 0) zero no) false]⟩
  let some t@(.move (.split 1) _) ← (refute (← IO.mkRef 2) x).run j
    | throw (.userError "discarded a wider split on a tie")
  unless Case.check j.T (fun _ _ => false) deep x t do
    throw (.userError "the wider split did not replay")

-- Four independent clauses of the form b || !b need four questions.
-- Flattening the conjunction asks all fifteen questions of a binary tree.
private def clauses (c : Context) : IO Unit := do
  let fields := List.range 4
  let field := fun i => Core.op (.proj i) [.var 0]
  let both := fun b => Core.ite b yes (.op .not [b])
  let body := fields.foldr (fun i rest => Core.ite (both (field i)) rest no) yes
  let prog : Prog := ⟨[body, .ite body (field 0) no], [], []⟩
  let cube : Cube := ⟨fields.map fun _ => .fin [.bool false, .bool true], []⟩
  let shape := Sv.con 0 (fields.map Sv.cell)
  let h : Hint := { shape, cube, q := prog, preds := [] }
  let x : Ctx := ⟨cube, []⟩
  let j ← Probe.jobOf { c with base := { c.base with prog } } h {} { own := 4096 } "own"
  let some w ← (whyTrue x .model 0 shape none none).run j | throw (.userError "lost a tautology")
  unless w.check j.T [] x .model 0 true shape do throw (.userError "invalid conjunction proof")
  let questions := (Why.asks w).length
  if questions > fields.length then throw (.userError s!"asked {questions} questions for four clauses")
  if (← (whyTrue x .model 1 shape none none).run j).isSome then
    throw (.userError "proved that an unconstrained flag must be set")

def main : IO Unit := do
  let c : Context := ⟨⟨.full, ⟨[], [], []⟩, 0, [], .bool, false, false, none, []⟩, []⟩
  let cube : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let h : Hint := { shape := .cell 0, cube, q := c.base.prog, preds := [] }
  let j ← Probe.jobOf c h {} {} "step"
  clauses c
  alternatives j
  wider j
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
