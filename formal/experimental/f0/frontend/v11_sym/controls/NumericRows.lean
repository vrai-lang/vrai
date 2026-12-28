import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

-- Each optional value x lies between its presence bit g and 50g.
-- All slots may be absent even though a separate counter must be positive.
-- Quadrupling the width should cost much less
-- than eliminating one variable at a time over the remaining rows.
private def slotCost (width : Nat) : IO Nat := do
  let doms := List.replicate width (.fin [.bool false, .bool true] : Dom) ++ List.replicate width .int
  let facts := (List.range width).flatMap fun i =>
    [Atom.mk 0 [(1, i), (-1, width + i)], Atom.mk 0 [(-50, i), (1, width + i)]]
  let c : Cube := ⟨doms ++ [.int], ⟨1, [(-1, 2 * width)]⟩ :: facts⟩
  let before ← IO.getNumHeartbeats
  if (contradiction c).isSome then throw (.userError "refuted a table with all slots absent")
  return (← IO.getNumHeartbeats) - before

def main (args : List String) : IO Unit := do
  let narrow ← slotCost 24
  let wideCost ← slotCost 96
  unless wideCost < 8 * narrow do
    throw (.userError s!"optional slot search grew too fast: {narrow} to {wideCost} heartbeats")
  -- Only the finite domain excludes zero. Its lower bound must reach
  -- the last inequality through the two links, past the unrelated fact.
  let chain := fun lo => (⟨[.fin [.int lo, .int 3], .int, .int, .int],
    [⟨0, [(1, 2)]⟩, ⟨0, [(1, 3)]⟩, ⟨0, [(1, 1), (-1, 2)]⟩, ⟨0, [(1, 0), (-1, 1)]⟩]⟩ : Cube)
  let some ws := contradiction (chain 1) | throw (.userError "lost a domain bound across two links")
  unless ws == [1, 0, 1, 1] && (chain 1).refutes ws && (contradiction (chain 0)).isNone do
    throw (.userError "wrong witness across an unrelated inequality")
  -- The first pivot changes the second row and its right-hand side.
  let row := fun (xs : Array Float) => FloatArray.mk xs
  unless support 2 #[row #[1, 0, 1], row #[1, 1, 3]] == some [0, 1] do
    throw (.userError "lost a column in a two-pivot system")
  let wide := (Array.replicate 256 (0 : Float)).push 2 |>.push 4
  unless support 257 #[row wide] == some [256] do
    throw (.userError "lost the last column of a wide row")
  unless support 1 #[row #[1, 1], row #[1, 2]] == none do
    throw (.userError "found support for inconsistent right-hand sides")
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  let values := [V.int (-9), .int (-5), .int (-13), .int (-9)]
  unless overDomain 3 values == some (-15) && overDomain (-2) values == some 26 &&
      overDomain 0 values == some 0 && (overDomain 0 []).isNone &&
      overDomain 2 [.bool false, .bool true] == some 2 &&
      overDomain (-2) [.bool false, .bool true] == some 0 do
    throw (.userError "wrong extremum for a signed coefficient or an empty domain")
  -- A missing bound differs from a negative one. Two marks on the same
  -- cell must take their maximum at a single possible value.
  let c : Cube := ⟨[.fin [.int 7, .int 2, .int 5], .fin [], .mark 0 [.int 7], .mark 0 [.int 5]], []⟩
  unless c.overTerm (-3) 0 == some (-6) && (c.overTerm 0 1).isNone &&
      c.overAll 2 [(3, 2), (4, 3)] == some 4 do
    throw (.userError "wrong finite bound for a negative weight, empty domain or disjoint marks")
  -- Cross the same cell twice, then return to an earlier one. A mark
  -- encountered after a plain term must still share its value with the next.
  let d : Cube := ⟨[.fin [.int 2, .int 7], .int], [⟨-5, [(1, 1)]⟩]⟩
  unless d.overTerms [(1, 1), (2, 1), (-3, 0)] == some 9 &&
      (d.overTerms [(1, 1), (1, 2)]).isNone &&
      c.overTerms [(1, 0), (3, 2), (4, 3)] == some 11 do
    throw (.userError "wrong bound after a repeated cell, missing domain or mark")
  -- The first step grows an empty map. The next two add and consume triples.
  checkModel dump "mc_reachability" "graph_7" (steps := 3)
  -- The fifth step adds a vertex outside INITIALS and a pair to the search tree.
  checkModel dump "tlcmc" "graph_7" (steps := 5)
  -- Only the zero integer and false flag together satisfy the tight bound.
  let bound := fun (k : Int) => (⟨[.fin [.int 2, .int 0], .fin [.bool false, .bool true], .mark 1 [.bool true]],
    [⟨k, [(2, 0), (3, 1)]⟩]⟩ : Cube)
  let some ws := contradiction (bound 1) | throw (.userError "lost a strict positive lower bound")
  unless (bound 1).refutes ws && (contradiction (bound 0)).isNone do
    throw (.userError "lost the satisfying zero values")
  checkModel dump "btree" "mc" (proposedOnly := true)
  -- The first pivot has ratio zero. The next fixes y = 1, so
  -- 3x - 2y = 0 needs a fractional x, and 3x + 2y = 0 is impossible.
  let solve := fun (a : Rat) => nonneg 2 #[#[3, a], #[0, 1]] #[0, 1]
  unless solve (-2) == some #[2 / 3, 1] && (solve 2).isNone do
    throw (.userError "wrong nonnegative solution after a zero ratio pivot")
  -- A strong bound with different terms cannot prove the query.
  -- A weaker bound on those exact terms still sets the cutoff.
  let diff := fun (k : Int) => (⟨k, [(1, 0), (-1, 1)]⟩ : Atom)
  let bounds : Cube := ⟨[.int, .int, .int],
    [⟨2 ^ 80, [(1, 2), (-1, 1)]⟩, ⟨2 ^ 80, [(1, 0), (1, 2)]⟩, diff (-4)]⟩
  unless bounds.entails (diff (-5)) && bounds.entails (diff (-4)) && !bounds.entails (diff (-3)) do
    throw (.userError "a different term list changed the stored bound")
  -- A failed constant comparison can still be entailed on an inconsistent cube.
  let big := Atom.const (2 ^ 80)
  let .ok true := bounds.le big big | throw (.userError "missed equal large constants")
  let .ok true := bounds.le (.const (-2 ^ 80)) big | throw (.userError "missed signed order")
  let .ok false := bounds.le big (.const 0) | throw (.userError "ignored the larger constant")
  let inconsistent : Cube := ⟨[], [.const 4]⟩
  let .ok true := inconsistent.le (.const 2) (.const 0) | throw (.userError "ignored stored bound")
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.map (.range 1 2) .int
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run {})
  let a := pairOf (.int 1) (.int (-10))
  let b := pairOf (.int 2) (.int 73)
  unless fits p sk (.list []) && fits p sk (.list [b]) && fits p sk (.list [a, b]) do
    throw (.userError "a growing integer map did not fit")
  if fits p sk (.list [pairOf (.int 3) (.int 0)]) || fits p sk (.list [pairOf (.int 1) (.bool false)]) then
    throw (.userError "an invalid map key or value fit")
  -- Both marks must be absent. Together they cover every value,
  -- including one in both sets. Adding an uncovered value makes this possible.
  let absent := fun (extra : List V) => (⟨[.fin ([.int 0, .int 1, .int 2] ++ extra),
    .mark 0 [.int 0, .int 1], .mark 0 [.int 1, .int 2]], [⟨0, [(1, 1)]⟩, ⟨0, [(1, 2)]⟩]⟩ : Cube)
  let some witness := contradiction (absent []) | throw (.userError "missed covering marks")
  unless (absent []).refutes witness && (contradiction (absent [.int 3])).isNone do
    throw (.userError "wrong contradiction for overlapping marks")
  -- At 1 both marks contribute to one fact. Neither coefficient alone
  -- reaches the required sum, so 5 is attainable but 6 is not.
  let overlap := fun (k : Int) => ({ absent [] with facts := [⟨k, [(-2, 1), (-3, 2)]⟩] } : Cube)
  let some both := contradiction (overlap 6) | throw (.userError "missed impossible mark sum")
  unless (overlap 6).refutes both && (contradictionBy (overlap 5)).isNone do
    throw (.userError "lost one contribution at a shared value")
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
  -- The final result fits in both orders. The intermediate sum must
  -- still fault if it crosses either end of the signed range.
  let sum := fun (xs : List Int) => sTotal ⟨[], []⟩ (.const 0) (xs.map fun x => .val (.int x))
  for (edge, step) in [(lowest true 64, -1), (highest true 64, 1)] do
    let .fault := sum [edge, step, -step] | throw (.userError "missed an overflowing partial sum")
    let .ok (.val (.int z)) := sum [edge, -step, step] | throw (.userError "rejected an in-range sum")
    unless z == edge do throw (.userError "wrong sum at the signed limit")
  -- Two incompatible pairs with equal elimination cost. Reversing the
  -- cell numbers must not change which pair supplies the first witness.
  for i in [0, 1] do
    let pair := fun j => [Atom.mk 2 [(-1, j)], Atom.mk (-1) [(1, j)]]
    let tied : Cube := ⟨[.int, .int], pair i ++ pair (1 - i)⟩
    let some ws := contradiction tied | throw (.userError "missed tied contradictions")
    unless ws == [0, 0, 1, 1] && tied.refutes ws do
      throw (.userError "a cell number broke an elimination tie")
  -- 2x ≤ y, x ≥ 1 and y ≤ 1 require two eliminations. The unused
  -- bound on z keeps its slot in the middle of the witness.
  let system := fun (lo : Int) => (⟨[.int, .int, .int],
    [⟨0, [(2, 0), (-1, 1)]⟩, ⟨0, [(1, 2)]⟩, ⟨lo, [(-1, 0)]⟩, ⟨-1, [(1, 1)]⟩]⟩ : Cube)
  let some ws := contradiction (system 1) | throw (.userError "missed incompatible bounds")
  unless ws == [1, 0, 2, 1] && (system 1).refutes ws do
    throw (.userError "the weights lost a coefficient or shifted a fact")
  if (contradiction (system 0)).isSome || (system 0).refutes ws then
    throw (.userError "refuted compatible bounds")
  -- The first bound on x + y loses to a stronger one. Its equal
  -- successor and a bound on x + z must not displace the winner.
  let xy := fun (k : Int) => (⟨k, [(1, 0), (1, 1)]⟩ : Atom)
  let tied : Cube := ⟨[.int, .int, .int],
    [xy 0, xy 1, xy 1, ⟨2, [(1, 0), (1, 2)]⟩, ⟨0, [(-1, 0), (-1, 1)]⟩]⟩
  let some ws := contradiction tied | throw (.userError "lost a bound with a shared first term")
  unless ws == [0, 1, 0, 0, 1] && tied.refutes ws do
    throw (.userError "wrong witness after a stronger bound and a tie")
  -- A fixed cell already contradicts the second fact. Widening later
  -- inequalities must not require preparing all their terms and bounds.
  let cost := fun (width : Nat) => do
    let ts := (List.range width).map fun i => ((1 : Int), i + 1)
    let more := (List.range 48).map fun i => Atom.mk (-Int.ofNat i) ts
    let c : Cube := ⟨.fin [.int 2] :: List.replicate 64 (.fin [.int 0, .int 1]),
      ⟨-2, [(1, 0)]⟩ :: ⟨-1, [(1, 0)]⟩ :: more⟩
    let before ← IO.getNumHeartbeats
    let some ws := contradiction c | throw (.userError "missed the fixed cell contradiction")
    unless ws == [0, 1] && c.refutes ws do
      throw (.userError "the fixed cell lost its original fact position")
    return (← IO.getNumHeartbeats) - before
  let short ← cost 2
  let long ← cost 64
  unless long < 2 * short do
    throw (.userError s!"unneeded terms after a contradiction cost {long} vs {short} heartbeats")
  -- Either finite lower bound contradicts its upper bound. On a tie the
  -- second distinct cell wins, even when the first cell occurs again.
  for i in [0, 1] do
    let cap := fun j => Atom.mk (-1) [(1, j)]
    let tied := fun lo => (⟨List.replicate 2 (.fin [.int lo, .int 4]),
      [cap i, cap (1 - i), cap i]⟩ : Cube)
    let some ws := contradiction (tied 2) | throw (.userError "lost a finite lower bound")
    unless ws == [0, 1] && (tied 2).refutes ws && (contradiction (tied 1)).isNone do
      throw (.userError "finite bounds changed order or excluded the endpoint")
