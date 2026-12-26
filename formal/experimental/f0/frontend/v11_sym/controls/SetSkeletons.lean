import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

/-- A member-only test can be enforced by the shape. Check every subset
against the original invariant, including sets with a forbidden member. -/
private def checkMembership (axis : Ty) (shape : Sv) (sk : Skeleton) : IO Unit := do
  let .pick _ xs := shape | throw (.userError "expected membership bits")
  let program := fun e => (⟨.full, ⟨[e], [], []⟩, 0, [0], .set axis, false, false, none, []⟩ : Program)
  let nonneg := Core.all (.var 0) (.op (.rel .le) [.lit (.int 0), .var 0])
  let skipOne := Core.all (.var 0) (.op .ne [.var 0, .lit (.int 1)])
  let p := program (.ite nonneg skipOne no)
  let h := (hintOf p p shape sk 0).1
  unless h.preds.isEmpty do throw (.userError "membership still needs a predicate over subsets")
  let narrowed := { sk with doms := h.cube.doms.toArray, facts := h.cube.facts.toArray }
  for mask in List.range (2 ^ xs.length) do
    let state := shape.inst fun i => .bool (mask.testBit i)
    let .ok (.bool expected) := eval p.prog budget [state] (.call 0 [.var 0])
      | throw (.userError "failed to evaluate the original invariant")
    unless fits h.shape narrowed state == expected do
      throw (.userError s!"wrong membership at mask {mask}")
  -- A guard may let the member through. An unknown or faulting body also
  -- cannot justify removing a slot from the proposed universe.
  let guarded := Core.ite (.op .isEmpty [.var 0]) skipOne yes
  let dependent := Core.all (.var 0) (.op .ne [.var 0, .op .len [.var 1]])
  let fault := Core.all (.var 0) (.op .eq [.var 0, .op .head [.list []]])
  for e in [guarded, dependent, fault] do
    let q := program e
    let other := (hintOf q q shape sk 0).1
    unless other.shape == shape && other.cube.doms == sk.doms.toList do
      throw (.userError "a conditional or undecided test changed the set domain")

/-- Exercise every key, including ones the first transitions need not produce. -/
private def checkKeys : IO Unit := do
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let o : Options := {}
  let axis := Ty.range (-2) 2
  let pair := Ty.tuple [axis, axis]
  let make := fun t => (skeleton env o.cap o.span o.seq o.ints (.set t) (.list []) "s").run {}
  let (set, bits) ← IO.ofExcept (make axis)
  checkMembership axis set bits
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
