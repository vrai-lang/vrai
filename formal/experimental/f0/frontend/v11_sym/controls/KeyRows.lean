import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let t := Ty.map (.opt .int) .int
  let plain := pairOf (.con 0 []) (.int 2)
  let numbered := fun n => pairOf (.con 1 [.int n]) (.int 1)
  for initial in [[], [numbered 0]] do
    let (p, sk) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list initial) "s").run {})
    let accepts := fun xs => fits p sk (.list xs)
    unless accepts [] && accepts [plain] && accepts [numbered (-30)] && accepts [plain, numbered 97] do
      throw (.userError "a map could not change keys, payloads or counts")
    if accepts [numbered 1, plain] || accepts [plain, plain] || accepts [numbered 0, numbered 1] ||
        accepts [pairOf (.con 1 [.bool true]) (.int 1)] || accepts [pairOf (.con 0 []) (.bool false)] ||
        accepts [pairOf (.con 2 []) (.int 1)] then
      throw (.userError "a reordered, extra or malformed row fit")
  let (bounded, bs) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run
    { observed := [([1, 0], [.int 2, .int 7])] })
  unless fits bounded bs (.list []) && fits bounded bs (.list [plain, numbered 2]) &&
      fits bounded bs (.list [numbered 7]) && !fits bounded bs (.list [numbered 3]) do
    throw (.userError "the proposed payload domain was ignored or applied to another constructor")
  let (counts, cs) ← IO.ofExcept ((skeleton env 2 1 0 0 t (.list []) "s").run
    { observed := [([0], [.int 2, .int 3]), ([1], [.int 1])] })
  unless fits counts cs (.list [plain, numbered 9]) &&
      !fits counts cs (.list [pairOf (.con 0 []) (.int 1)]) &&
      !fits counts cs (.list [pairOf (.con 1 [.int 9]) (.int 2)]) do
    throw (.userError "a count was admitted for the wrong constructor")
  let shared := V.list [numbered 1, numbered 2]
  let (fixed, keys) ← IO.ofExcept ((skeleton env 2 1 0 0 t shared "s").run {})
  unless fits fixed keys shared do
    throw (.userError "a map with two fixed keys of the same tag lost its existing representation")
  checkModel dump "ewd998_pcal" "three" true 2
