import CheckSkeleton

open F0.V11 F0.V11.Sym F0.V11.Sym.Make CheckSkeleton

-- An unchanged slot should reduce without looking up its domain, even in a
-- cube the kernel cannot unfold. A different slot still needs evidence.
example (c : Cube) : c.fits [.cell 17] (.cell 0) (.cell 17) = true := rfl

private def bits : Cube := ⟨List.replicate 2 (.fin [.bool false, .bool true]), []⟩

example : bits.fits [.cell 0] (.cell 0) (.cell 1) = false := rfl
example : bits.still 0 [true] [.cell 1] = false := rfl

-- Distinct slots can still denote the same value after a split.
example : ((bits.fix 0 (.bool true)).fix 1 (.bool true)).fits [.cell 0] (.cell 0) (.cell 1) = true := rfl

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

/-- A membership read on one row should leave every other member unknown,
even when the row is small enough to enumerate its powerset. -/
private def checkMapMembers (env : Env) (o : Options) (e : Core) : IO Unit := do
  let row := fun (k : Bool) (s : V) => V.con 0 [.bool k, s]
  let table := fun a b => V.list [row false a, row true b]
  let t := Ty.map .bool (.set (.range 1 3))
  let empty := table (.list []) (.list [])
  let p : Program := ⟨.full, ⟨[e], [], []⟩, 0, [0], .tuple [t, t], false, false, none, []⟩
  let (state, sk) ← IO.ofExcept ((skeleton env o.cap o.span o.seq o.ints (.tuple [t, t])
    (.con 0 [empty, empty]) "messages").run { byMember := memberRows p })
  let .con _ [shape, other] := state | throw (.userError "missing maps")
  let cube : Cube := ⟨sk.doms.toList, sk.facts.toList⟩
  let .ok (.cell _) := sGet cube [other, .val (.bool false)]
    | throw (.userError "a whole-set read lost its finite cell")
  let .ok sent := sGet cube [shape, .val (.bool false)] | throw (.userError "missing row")
  let .ok (.cell i) := sMem cube [.val (.int 2), sent]
    | throw (.userError "reading one member still asks for a whole subset")
  -- Only the middle key is absent from the upper bound.
  for bit in [false, true] do
    let fixed := cube.fix i (.bool bit)
    let .ok (.val (.bool ok)) := sSubset fixed [sent, .val (.list [.int 1, .int 3])]
      | throw (.userError "subset asked about an unrelated member")
    if ok == bit then throw (.userError "subset misread the excluded member")
  let sets := F0.V11.subsets [.int 1, .int 2, .int 3]
  for a in sets do
    for b in sets do
      let value := V.con 0 [table a b, empty]
      let .list xs := a | throw (.userError "expected a set")
      for bit in [false, true] do
        let fixed := { sk with doms := sk.doms.set! i (.fin [.bool bit]) }
        unless fits state fixed value == (bit == xs.contains (.int 2)) do
          throw (.userError "the bit constrained the wrong member or row")
  if fits state sk (.con 0 [table (.list []) (.list [.int 4]), empty]) then
    throw (.userError "an out-of-range map member fit")

/-- Exercise every key, including ones the first transitions need not produce. -/
private def checkKeys : IO Unit := do
  let env : Env := { decls := [], aliases := [], funcs := [], acts := [] }
  let o : Options := {}
  let rows := Core.lit (.list [.bool false, .bool true])
  let keys := Core.lit (.list [.int 1, .int 2, .int 3])
  let getRow := fun n f => Core.op .get [.op (.proj f) [.var (n + 1)], .var n]
  let body := Core.ite (.op .mem [.var 0, getRow 1 0]) (.op .isEmpty [getRow 1 1]) yes
  checkMapMembers env o (.all rows (.all keys body))
  checkMapMembers env o (.all rows (.op .subset [getRow 0 0, getRow 0 1]))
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
