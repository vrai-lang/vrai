import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "stale_shrink" "patient"
  checkModel dump "stale_shrink" "patient_waits_twice"
  checkModel dump "history_read_index" "flat"
  checkModel dump "huang" "five"
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.seq (.tuple [.int, .range 1 3])
  let (shape, sk) ← IO.ofExcept ((skeleton env 3 1 2 0 t (.list []) "s").run {})
  let a := V.con 0 [.int (-9), .int 3]
  let b := V.con 0 [.int 20, .int 1]
  let accepts := fun xs => fits shape sk (.list xs)
  unless accepts [] && accepts [a] && accepts [b, a] do
    throw (.userError "unused slots or integer fields rejected a valid sequence")
  if accepts [a, b, a] || accepts [.con 1 [.int 0, .int 2]] || accepts [.con 0 [.int 0]] ||
      accepts [.con 0 [.int 0, .int 4]] || accepts [.con 0 [.bool true, .int 1]] then
    throw (.userError "an overlong sequence or invalid row fit")
  let (wide, cells) ← IO.ofExcept ((skeleton env 2 1 2 0 t (.list []) "s").run {})
  let fitsRows := fun xs => fits wide cells (.list xs)
  unless fitsRows [] && fitsRows [a] && fitsRows [b, a] do
    throw (.userError "a range wider than the cell cap lost an endpoint or an empty slot")
  if fitsRows [.con 0 [.int 0, .int 0]] || fitsRows [.con 0 [.int 0, .int 4]] ||
      fitsRows [a, b, a] then
    throw (.userError "a wide range allowed an invalid sequence")
  let unlisted := Ty.seq (.tuple [.int, .opt .bool])
  if let .ok _ := (skeleton env 2 1 2 0 unlisted (.list []) "s").run {} then
    throw (.userError "a nonnumeric field exceeded the cell cap")
