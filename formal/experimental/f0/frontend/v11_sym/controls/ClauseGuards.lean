import SymHint

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

private def checkMembers : IO Unit := do
  let sk : Skeleton := { doms := Array.replicate 3 (.fin [.bool false, .bool true]) }
  let shape := Sv.pick [.cell 0, .cell 1, .cell 2] [.val (.int 0), .val (.int 1), .val (.int 2)]
  let onlyOne := Core.all (.var 0) (.op .eq [.var 0, .lit (.int 1)])
  let p : Program := ⟨.full, ⟨[onlyOne], [], []⟩, 0, [0], .set .int, false, false, none, []⟩
  let h := (hintOf p p shape sk 0).1
  -- Exclude zero and two separately. One itself requires no test.
  unless h.preds.length == 2 do
    throw (.userError s!"expected two clauses, got {h.preds.length}")
  for mask in List.range 8 do
    let state := shape.inst fun i => .bool (mask.testBit i)
    let results : Option (List Bool) := h.preds.mapM fun (_, f) =>
      match eval h.q budget [state] (.call f [.var 0]) with
      | .ok (.bool b) => some b
      | _ => none
    let some bs := results | throw (.userError s!"clause failed for mask {mask}")
    unless bs.all id == (!(mask.testBit 0) && !(mask.testBit 2)) do
      throw (.userError s!"wrong membership guards for mask {mask}")

def main : IO Unit := do
  let sk : Skeleton := { doms := #[.fin [.bool false, .bool true]] }
  let fault : Core := .choose (.list []) yes
  -- Only the last clause can fault. It needs the guard precisely in the second example.
  for (other, guarded) in [(Make.no, false), (fault, true)] do
    let first := Core.op .head [.var 0]
    let rhs := Core.let_ (.list [.var 0]) (.let_ (.ite first yes other) (.var 0))
    let both := Core.ite (.var 0) rhs Make.no
    let p : Program := ⟨.full, ⟨[both], [], []⟩, 0, [0], .bool, false, false, none, []⟩
    let h := (hintOf p p (.cell 0) sk 0).1
    let [(.hint, left), (.hint, right)] := h.preds | throw (.userError "expected both clauses")
    for b in [false, true] do
      let run := fun f => eval h.q budget [.bool b] (.call f [.var 0])
      let .ok (.bool l) := run left | throw (.userError "first clause failed")
      let .ok (.bool r) := run right | throw (.userError "second clause lost its guard")
      unless l == b && r == (guarded || b) do
        throw (.userError s!"wrong clauses at {b}, guarded {guarded}")
  checkMembers
  IO.println "independent and guarded bindings and all eight subsets passed"
