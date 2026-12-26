import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  -- The first step grows an empty map. The next two add and consume triples.
  checkModel dump "mc_reachability" "graph_7" (proposedOnly := true) (steps := 3)
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.map (.range 1 2) .int
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run {})
  let a := pairOf (.int 1) (.int (-10))
  let b := pairOf (.int 2) (.int 73)
  unless fits p sk (.list []) && fits p sk (.list [b]) && fits p sk (.list [a, b]) do
    throw (.userError "a growing integer map did not fit")
  if fits p sk (.list [pairOf (.int 3) (.int 0)]) || fits p sk (.list [pairOf (.int 1) (.bool false)]) then
    throw (.userError "an invalid map key or value fit")
