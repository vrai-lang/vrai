import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "disruptor_mpmc" "mpmc"
  checkModel dump "disruptor_mpmc" "mpmc_liveliness"
  checkModel dump "checkpoint_coordination" "three"
  checkModel dump "lamport_mutex" "three_procs"
  checkModel dump "ewd998_chan" "three"
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [],
                     consts := [("lo", .int, .int (-2)), ("hi", .int, .int 3)] }
  let make := fun cap => (skeleton env cap 1 0 0 (.opt .int) (.con 0 []) "s").run {}
  let (shape, sk) ← IO.ofExcept (make 7)
  let accepts := fun n => fits shape sk (.con 1 [.int n])
  unless fits shape sk (.con 0 []) && [-2, 0, 1, 3].all accepts do
    throw (.userError "a payload inside the interval did not fit")
  if accepts (-3) || accepts 4 then throw (.userError "an out-of-domain payload fit")
  if let .ok _ := make 6 then throw (.userError "the option exceeded the cap")
  -- A queue can alternate constructors and repeat a tag. Constants do not bound Int.
  let t := Ty.seq (.opt .int)
  let (queue, cells) ← IO.ofExcept ((skeleton env 8 1 2 0 t (.list []) "s").run {})
  let empty := V.con 0 []
  let low := V.con 1 [.int (-3)]
  let high := V.con 1 [.int 4]
  let seats := fun xs => fits queue cells (.list xs)
  unless [[], [low], [empty, high], [low, empty], [high, low]].all seats do
    throw (.userError "a queue dropped a tag or bounded an integer by the constants")
  if [[low, empty, high], [.con 2 []], [.con 1 []], [.con 1 [.bool true]]].any seats then
    throw (.userError "an overlong queue or malformed payload fit")
  let (_, layout) := (Request.shape env 8 t).run {}
  unless layout.unbounded && layout.wide.isEmpty && layout.listed == 2 do
    throw (.userError "the proposer still lists an integer interval for tagged slots")
  let bounded := Ty.seq (.opt (.range 3 10))
  let (p, sk) ← IO.ofExcept ((skeleton env 2 1 2 0 bounded (.list []) "s").run {})
  let accepts := fun n => fits p sk (.list [empty, .con 1 [.int n]])
  unless fits p sk (.list []) && accepts 3 && accepts 10 && !accepts 2 && !accepts 11 do
    throw (.userError "a tagged slot lost its declared bounds or required an absent payload")
