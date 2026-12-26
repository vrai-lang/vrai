import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  -- Four steps reach both variants with payloads, including the set of other processes.
  checkModel dump "dijkstra_mutex" "four" (steps := 4)
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.map .bool (.opt (.range 1 2))
  let a := pairOf (.bool false) (.con 0 [])
  let b := fun n => pairOf (.bool true) (.con 1 [.int n])
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list [a, b 1]) "s").run {})
  let accepts := fun xs => fits p sk (.list xs)
  unless accepts [a, b 2] && accepts [pairOf (.bool false) (.con 1 [.int 1]), pairOf (.bool true) (.con 0 [])] do
    throw (.userError "a change of tag or payload failed")
  if accepts [a] || accepts [b 1, a] || accepts [a, b 3] || accepts [a, b 1, b 2] ||
      accepts [a, pairOf (.bool true) (.con 2 [])] || accepts [a, pairOf (.bool false) (.con 1 [.int 2])] then
    throw (.userError "the map admitted a missing, reordered or repeated key or an invalid variant")
