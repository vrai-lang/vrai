import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "ewd998_pcal" "three"
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let entry := fun n => pairOf (.con 1 [.int n]) (.int 2)
  let unitKey := pairOf (.con 0 []) (.int 1)
  let make := fun t xs => (skeleton env 2 1 0 0 (.map (.opt t) .int) (.list xs) "s").run {}
  for initial in [[], [entry 0]] do
    let (p, sk) ← IO.ofExcept (make .int initial)
    let accepts := fun xs => fits p sk (.list xs)
    unless [[], [unitKey], [entry (-7)], [unitKey, entry 5], [entry 4, entry 9]].all accepts do
      throw (.userError "tagged map keys were fixed by the initial entries")
    if [[unitKey, entry 1, entry 2], [pairOf (.con 2 []) (.int 1)],
        [pairOf (.con 1 []) (.int 1)], [pairOf (.con 0 []) (.bool true)]].any accepts then
      throw (.userError "an over-cap map or malformed entry fit")
  let (p, sk) ← IO.ofExcept (make (.range 3 9) [])
  let accepts := fun n => fits p sk (.list [unitKey, entry n])
  unless accepts 3 && accepts 9 && !accepts 2 && !accepts 10 do
    throw (.userError "a key lost its conditional bounds")
  let (_, layout) := (Request.shape env 2 (.map (.opt (.range 3 9)) .int)).run {}
  unless layout.range == 7 && layout.listed == 2 && layout.unbounded && layout.wide.isEmpty do
    throw (.userError "the proposer missed the key variants, their range or the integer value")
