import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  -- The first step grows an empty map. The next two add and consume triples.
  checkModel dump "mc_reachability" "graph_7" (steps := 3)
  -- The fifth step adds a vertex outside INITIALS and a pair to the search tree.
  checkModel dump "tlcmc" "graph_7" (steps := 5)
  checkModel dump "btree" "mc" (proposedOnly := true)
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
  -- The marked system 3x + 2m ≤ 0, x ≥ lo has a solution at
  -- lo = 0. At lo = 1 the witness has to cancel the free variable x.
  let marked := fun (lo : Int) => (⟨[.fin [.int 0, .int 1], .mark 0 [.int 0], .int],
    [⟨0, [(3, 2), (2, 1)]⟩, ⟨lo, [(-1, 2)]⟩]⟩ : Cube)
  let some weights := contradiction (marked 1) | throw (.userError "missed an inconsistent marked system")
  unless (marked 1).refutes weights && (contradiction (marked 0)).isNone do
    throw (.userError "wrong marked solution with a free integer")
  -- Combine ordinary and marked columns with a free integer.
  -- At x = 0 either value of d gives d + 2[d = -1] = 1.
  let mixed := fun (lo : Int) => (⟨[.fin [.int (-1), .int 1], .mark 0 [.int (-1)], .int],
    [⟨-1, [(3, 2), (2, 1), (1, 0)]⟩, ⟨lo, [(-1, 2)]⟩]⟩ : Cube)
  let some ws := contradiction (mixed 1) | throw (.userError "missed the mixed lower bound")
  unless (mixed 1).refutes ws && (contradiction (mixed 0)).isNone do
    throw (.userError "wrong witness for mixed columns")
  -- A zero column separates the two facts needed to cancel x.
  let sparse := fun (lo : Int) => (⟨[.int, .fin [.bool false], .mark 1 [.bool true]],
    [⟨0, [(1, 0)]⟩, ⟨0, [(1, 2)]⟩, ⟨lo, [(-1, 0)]⟩]⟩ : Cube)
  let some witness := contradiction (sparse 1) | throw (.userError "missed separated coefficients")
  unless (sparse 1).refutes witness && (contradiction (sparse 0)).isNone do
    throw (.userError "wrong witness across a zero column")
  let (tree, rows) ← IO.ofExcept (make (.set (.tuple [axis, axis])))
  unless fits tree rows (.list [pairOf (.int (-6)) (.int (-3))]) &&
      !fits tree rows (.list [pairOf (.int (-8)) (.int 0)]) do
    throw (.userError "range pairs lost their bounds or were limited to a constant")
  let (level, slots) ← IO.ofExcept (make (.map axis .int))
  unless fits level slots (.list [pairOf (.int (-3)) (.int 30)]) &&
      !fits level slots (.list [pairOf (.int (-1)) (.int 30)]) do
    throw (.userError "an initially empty map did not use its key range")
