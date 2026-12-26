import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

/-- Exercise every key, including ones the first transitions need not produce. -/
private def checkKeys : IO Unit := do
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let o : Options := {}
  let axis := Ty.range (-2) 2
  let pair := Ty.tuple [axis, axis]
  let make := fun t => (skeleton env o.cap o.span o.seq o.ints (.set t) (.list []) "s").run {}
  let (shape, sk) ← IO.ofExcept (make pair)
  let .ok keys := elementsOf env depth pair | throw (.userError "expected a finite product")
  unless fits shape sk (.list keys) && keys.all (fun v => fits shape sk (.list [v])) do
    throw (.userError "the full set or one of its singletons did not fit")
  if fits shape sk (.list [.con 0 [.int 0, .int 3]]) then
    throw (.userError "an out-of-range key fit the set")
  let mixed := Ty.tuple [axis, .int]
  if (membershipKeys env o.cap mixed).isSome then throw (.userError "listed an unbounded integer axis")
  let (rows, cells) ← IO.ofExcept (make mixed)
  unless fits rows cells (.list [.con 0 [.int 2, .int 123]]) &&
      !fits rows cells (.list [.con 0 [.int 3, .int 123]]) do
    throw (.userError "numeric rows failed to preserve the finite axis")
  if let .ok _ := make (.tuple [axis, axis, axis]) then throw (.userError "expected an unsupported product")

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  for (file, model) in [("slush", "small"), ("slush", "medium"), ("paxos", "three_ballots"),
      ("paxos_commit", "two_rms"), ("pcon_proof", "mc"), ("sailfish", "three_nodes")] do
    checkModel dump file model
  checkKeys
