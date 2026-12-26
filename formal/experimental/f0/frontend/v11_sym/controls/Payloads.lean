import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "disruptor_mpmc" "mpmc"
  checkModel dump "disruptor_mpmc" "mpmc_liveliness"
  checkModel dump "checkpoint_coordination" "three"
  checkModel dump "lamport_mutex" "three_procs"
  checkModel dump "ewd998_chan" "three"
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [],
                     consts := [("lo", .int, .int (-2)), ("hi", .int, .int 3)] }
  let make := fun cap => (skeleton env cap 1 0 0 (.opt .int) (.con 0 []) "s").run {}
  let (shape, sk) ← IO.ofExcept (make 7)
  let accepts := fun n => fits shape sk (.con 1 [.int n])
  unless fits shape sk (.con 0 []) && [-2, 0, 1, 3].all accepts do
    throw (.userError "a payload inside the interval did not fit")
  if accepts (-3) || accepts 4 then throw (.userError "an out-of-domain payload fit")
  if let .ok _ := make 6 then throw (.userError "the option exceeded the cap")
