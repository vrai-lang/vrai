import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (_args : List String) : IO Unit := do
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let make := fun cap lo hi =>
    (skeleton env cap 1 0 0 (.map (.range lo hi) .int) (.list []) "s").run {}
  let entry := fun n => pairOf (.int n) (.int (-n))
  let (shape, sk) ← IO.ofExcept (make 16 1 50)
  let full := (List.range 50).map fun i => entry (Int.ofNat (i + 1))
  unless fits shape sk (.list full) do
    throw (.userError "a full map ran out of rows before the last declared key")
  let (p, cells) ← IO.ofExcept (make 2 (-2) 1)
  let accepts := fun xs => fits p cells (.list xs)
  for keys in subsets [entry (-2), entry (-1), entry 0, entry 1] do
    unless fits p cells keys do throw (.userError "a subset of the key range did not fit")
  if accepts [entry (-3)] || accepts [entry 2] || accepts [pairOf (.int 1) (.bool true)] ||
      accepts [entry 0, entry 0] || accepts [entry 1, entry (-1)] then
    throw (.userError "a bad key, value or ordering fit the map")
  let (wide, slots) ← IO.ofExcept (make 2 (-2) 2)
  unless fits wide slots (.list [entry (-2), entry 2]) &&
      !fits wide slots (.list [entry (-2), entry 0, entry 2]) do
    throw (.userError "a wider range did not retain the bounded row layout")
  -- A possible invalid key is not evidence about whether that row is present.
  let c : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let check := fun cube => sWithin [] cube typeDepth (.map (.range (-2) 1) .int)
    (.pick [.cell 0] [.val (entry 2)])
  let .need _ := check c | throw (.userError "decided a range check before resolving the invalid row")
  let .ok true := check (c.fix 0 (.bool false)) | throw (.userError "checked an absent key")
  let .ok false := check (c.fix 0 (.bool true)) | throw (.userError "missed an invalid key")
