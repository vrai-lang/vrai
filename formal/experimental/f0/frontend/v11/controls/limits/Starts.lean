import V11Search

/-! Exercise the compiled reader on initializers too large for a kernel replay control. -/
open F0.V11

def main (args : List String) : IO Unit := do
  let g ← graphFile "/dev/stdin"
  let expected ← args.mapM fun s => do
    let some n := s.toInt? | throw (IO.userError s!"expected an integer, got {s}")
    pure (V.con 0 [.int n])
  match readC g "complete" with
  | .ok c => unless c.base.starts = expected do throw (IO.userError "wrong initial states or order")
  | .error why => throw (IO.userError (Search.describe why))
  unless readC g "last_fault" matches .error (.stop .initFault) do
    throw (IO.userError "missing fault at the end of the domain")
