import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

def main (_args : List String) : IO Unit := do
  let flag := Dom.fin [.bool false, .bool true]
  let c : Cube := ⟨[flag, flag, flag, .int, .int, .int], []⟩
  let row := fun n i => Sv.con 0 [.val (.int n), .cell i]
  let table := Sv.pick [.cell 0, .cell 1, .cell 2] [row 1 3, row 2 4, row 3 5]
  let update := fun t k => sPut c [t, .val (.int k), .val (.int 17)]
  for k in [1, 2, 3] do
    let .ok written := update table k | throw (.userError "a write split on unrelated presence bits")
    let .ok σ := fitting c table written (Array.replicate 6 none)
      | throw (.userError "could not fit the symbolic write")
    let some cells := (seating c c.doms σ).mapM id | throw (.userError "missing cell")
    unless c.seats cells c && c.fits cells table written do
      throw (.userError "the checked landing refused the symbolic write")
    for mask in List.range 8 do
      let value := fun i => if i < 3 then V.bool (mask.testBit i) else V.int i
      let .list before := table.inst value | throw (.userError "expected a map")
      unless (written.inst value).same (.list (put (.int k) (.int 17) before)) do
        throw (.userError s!"wrong update for mask {mask}, key {k}")
  -- If the first occurrence is absent the second must be replaced, not retained.
  let repeated := Sv.pick [.cell 0, .cell 1] [row 1 3, row 1 4]
  let .need _ := update repeated 1 | throw (.userError "ignored a possible duplicate")
  let reversed := Sv.pick [.cell 0, .cell 1] [row 2 3, row 1 4]
  let .need _ := update reversed 2 | throw (.userError "ignored a possible smaller key")
