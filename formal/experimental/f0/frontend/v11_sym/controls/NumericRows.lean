import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  -- The first step grows an empty map. The next two add and consume triples.
  checkModel dump "mc_reachability" "graph_7" (steps := 3)
  -- The fifth step adds a vertex outside INITIALS and a pair to the search tree.
  checkModel dump "tlcmc" "graph_7" (steps := 5)
  checkModel dump "btree" "mc" (proposedOnly := true)
  -- The final result fits in both orders. The intermediate sum must
  -- still fault if it crosses either end of the signed range.
  let sum := fun (xs : List Int) => sTotal ⟨[], []⟩ (.const 0) (xs.map fun x => .val (.int x))
  for (edge, step) in [(lowest true 64, -1), (highest true 64, 1)] do
    let .fault := sum [edge, step, -step] | throw (.userError "missed an overflowing partial sum")
    let .ok (.val (.int z)) := sum [edge, -step, step] | throw (.userError "rejected an in-range sum")
    unless z == edge do throw (.userError "wrong sum at the signed limit")
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.map (.range 1 2) .int
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run {})
  let a := pairOf (.int 1) (.int (-10))
  let b := pairOf (.int 2) (.int 73)
  unless fits p sk (.list []) && fits p sk (.list [b]) && fits p sk (.list [a, b]) do
    throw (.userError "a growing integer map did not fit")
  if fits p sk (.list [pairOf (.int 3) (.int 0)]) || fits p sk (.list [pairOf (.int 1) (.bool false)]) then
    throw (.userError "an invalid map key or value fit")
  let axis := Ty.range (-8) (-2)
  let partialEnv := { env with consts := [("one", .set axis, .list [.int (-8)])] }
  let make := fun t => (skeleton partialEnv 2 1 2 0 t (.list []) "s").run {}
  for t in [Ty.set axis, Ty.seq axis, Ty.set (.tuple [axis, axis]), Ty.seq (.tuple [axis, axis])] do
    let (_, layout) := (Request.shape partialEnv 2 t).run {}
    if !layout.wide.isEmpty || layout.unbounded || layout.range != 7 || layout.listed > 2 then
      throw (.userError "the proposer lost a wide range or asked for a larger listing")
  for ty in [Ty.set axis, Ty.seq axis] do
    let (shape, cells) ← IO.ofExcept (make ty)
    let accepts := fun xs => fits shape cells (.list xs)
    unless accepts [] && accepts [.int (-4)] && accepts [.int (-8), .int (-2)] do
      throw (.userError "a partial constant narrowed a range or an unused slot needed a value")
    if accepts [.int (-9)] || accepts [.int (-1)] || accepts [.int 0] || accepts [.bool true] ||
        accepts [.int (-8), .int (-6), .int (-2)] then
      throw (.userError "an invalid range element or extra row fit")
  let (tree, rows) ← IO.ofExcept (make (.set (.tuple [axis, axis])))
  unless fits tree rows (.list [pairOf (.int (-6)) (.int (-3))]) &&
      !fits tree rows (.list [pairOf (.int (-8)) (.int 0)]) do
    throw (.userError "range pairs lost their bounds or were limited to a constant")
  let (level, slots) ← IO.ofExcept (make (.map axis .int))
  unless fits level slots (.list [pairOf (.int (-3)) (.int 30)]) &&
      !fits level slots (.list [pairOf (.int (-1)) (.int 30)]) do
    throw (.userError "an initially empty map did not use its key range")
