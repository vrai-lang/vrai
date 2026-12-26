import SymHint

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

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
  IO.println "independent and guarded bindings passed"
