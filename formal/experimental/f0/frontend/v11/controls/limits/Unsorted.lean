import V11Search

/-! The second block repeats every start in reverse order. Only the final start is new. -/
open F0.V11

def main : IO Unit := do
  let g ← graphFile "/dev/stdin"
  for m in ["complete", "misses_last"] do
    unless (m, none) ∈ g.lowered do throw (IO.userError s!"ordinary Spock rejected {m}")
    let c ← IO.ofExcept ((readC g m).mapError Search.describe)
    let starts := c.base.starts
    unless starts.length == 65537 && starts.zipIdx.all (fun (v, i) =>
        v.same (.con 0 [.int (if i < 65536 then 65535 - (i : Int) else 65536)])) do
      throw (IO.userError "wrong initial states or first-occurrence order")
    let some last := starts.getLast? | throw (IO.userError "missing final start")
    match m, c.base.diagnostic last with
    | "complete", .ok none | "misses_last", .ok (some (.predicateFalse 0)) => pure ()
    | _, _ => throw (IO.userError s!"wrong invariant result on the final start of {m}")
