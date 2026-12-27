import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "multi_paxos" "small"
  checkModel dump "multi_paxos" "mc"
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.set (.tuple [.bool, .map (.range 1 2) .bool])
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run {})
  let row := fun flag xs => V.con 0 [.bool flag, .list xs]
  let a := pairOf (.int 1) (.bool true)
  let b := pairOf (.int 2) (.bool false)
  let c : Cube := ⟨[.fin [.int 2]], []⟩
  let first := Sv.con 0 [.val (.int 1), bool true]
  for k in [Sv.val (.int 2), .cell 0] do
    let m := Sv.list [first, .con 0 [k, bool false]]
    let .ok (.val (.bool false)) := sGet c [m, .val (.int 2)]
      | throw (.userError "lost a map key after the first row")
    let .fault := sGet c [m, .val (.int 3)] | throw (.userError "a missing map key had a value")
  let x := row false [a, b]
  let y := row true [a, b]
  let accepts := fun xs => fits p sk (.list xs)
  unless accepts [] && accepts [x] && accepts [x, y] do
    throw (.userError "a set of rows with a full map did not fit")
  if accepts [row false [a]] || accepts [row true [b, a]] ||
      accepts [row true [a, pairOf (.int 2) (.int 0)]] then
    throw (.userError "the map skeleton missed a key, order or value mismatch")
  if accepts [x, row false [a, pairOf (.int 2) (.bool true)], y] then
    throw (.userError "an extra row was truncated")
  if let .ok _ := (skeleton env 1 1 0 0 t (.list []) "s").run {} then
    throw (.userError "an over-cap field got a cell")
