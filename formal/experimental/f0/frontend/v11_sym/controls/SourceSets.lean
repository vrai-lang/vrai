import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  checkModel dump "simplified_paxos" "four_replicas"
  checkModel dump "yo_yo_pruning" "all_graphs"
  checkModel dump "ewd687a" "mc"
  checkModel dump "fast_paxos" "four_replicas"
  let env : Env := {
    decls := [], aliases := [], funcs := [], acts := [],
    consts := [("a", .set .int, .list [.int (-1), .int 2]), ("b", .set .int, .list [.int 2, .int 5]),
      ("c", .set (.range 1 3), .list [.int 1])] }
  let make := fun cap t => (skeleton env cap 1 0 0 t (.list []) "s").run {}
  let (shape, sk) ← IO.ofExcept (make 3 (.set .int))
  unless fits shape sk (.list [.int (-1), .int 2, .int 5]) && fits shape sk (.list []) do
    throw (.userError "the union of matching constants did not fit")
  let outside := V.list [.int 1, .int 2]
  if fits shape sk outside then throw (.userError "a key of a different type fit")
  let .fault := fitting ⟨[], []⟩ shape (.val outside) (Array.replicate sk.doms.size none)
    | throw (.userError "the writer dropped an unexpected key")
  let c : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let tryBit := fun g => fitting c shape (.pick [g] [.val (.int 1)]) (Array.replicate sk.doms.size none)
  let .need (.split 0) := tryBit (.cell 0) | throw (.userError "a possible extra key needs a split")
  let .ok _ := tryBit (.lit false) | throw (.userError "an absent key blocked fitting")
  let pair := Ty.tuple [.bool, .int]
  let (p, s) ← IO.ofExcept (make 3 (.set pair))
  unless fits p s (.list [.con 0 [.bool true, .int 5]]) do
    throw (.userError "field order changed")
  if let .ok _ := make 2 (.set pair) then throw (.userError "the domain exceeded the cap")
  let (both, bits) ← IO.ofExcept (make 3 (.set (.tuple [.int, .int])))
  unless fits both bits (.list [.con 0 [.int 2, .int (-1)]]) do
    throw (.userError "two fields from the same source domain did not fit")
  let (opt, cells) ← IO.ofExcept (make 4 (.opt .int))
  unless fits opt cells (.con 0 []) && fits opt cells (.con 1 [.int 2]) &&
      !fits opt cells (.con 1 [.int 1]) do
    throw (.userError "the option domain was not checked")
  if let .ok _ := make 3 (.set .nat) then throw (.userError "an unrelated type received a domain")
