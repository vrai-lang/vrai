import SymHint

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

/-- Use the same fitting and independent seat and shape checks as a landing. -/
private def fits (shape : Sv) (sk : Skeleton) (v : V) : Bool := Id.run do
  let nil : Cube := ⟨[], []⟩
  let .ok σ := fitting nil shape (.val v) (Array.replicate sk.doms.size none) | return false
  let some cells := (seating nil sk.doms.toList σ).mapM id | return false
  return nil.seats cells ⟨sk.doms.toList, sk.facts.toList⟩ && nil.fits cells shape (.val v)

private def checkModel (dump file model : String) : IO Unit := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c init false
  let (env, t) ← IO.ofExcept (Make.stateType g model)
  let o : Options := { seq := 8, ints := 8 }
  let (shape, sk) ← IO.ofExcept ((skeleton env o.cap o.span o.seq o.ints t v "s").run {})
  let .ok (next, _) := c.base.look v | throw (.userError "no successors")
  unless !next.isEmpty && (v :: next).all (fits shape sk) do
    throw (.userError s!"{file}::{model} failed to fit the start and its successors")
  IO.println s!"{file}::{model} fits the start and {next.length} successors"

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
  for t in [Ty.tuple [axis, .int], .tuple [axis, axis, axis]] do
    if let .ok _ := make t then throw (.userError "expected an unsupported product")

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  for (file, model) in [("slush", "small"), ("slush", "medium"), ("paxos", "three_ballots"),
      ("paxos_commit", "two_rms"), ("pcon_proof", "mc"), ("sailfish", "three_nodes")] do
    checkModel dump file model
  checkKeys
