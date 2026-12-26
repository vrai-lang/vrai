import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

/-- Filter on the complement of a membership bit, as in a comprehension over
the elements missing from a collection. -/
def absent (c : Cube) : Sx Bool :=
  let keep := fun d => (Sv.truth d (.cell 1)).bind fun present =>
    Sx.ok (Sv.list (if present then [] else [.val (.int 1)]))
  (sOpen c keep (.lit true)).bind fun xs => .ok (!xs.isEmpty)

def main (_ : List String) : IO Unit := do
  let c : Cube := ⟨[.fin [.int 0, .int 1], .mark 0 [.int 1]], []⟩
  let proposed := marking 2 [absent] c
  let sk : Skeleton := { doms := proposed.doms.toArray }
  unless fits (.cell 0) sk (.int 0) && fits (.cell 0) sk (.int 1) do
    throw (.userError "a filter on a membership bit excluded a legal value")
  if fits (.cell 0) sk (.int 2) then
    throw (.userError "the underlying domain was weakened")
