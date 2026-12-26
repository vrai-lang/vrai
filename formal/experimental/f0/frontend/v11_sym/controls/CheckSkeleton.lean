import Request

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

namespace CheckSkeleton

/-- A proposed assignment must satisfy both checks used when landing on a state. -/
def fits (shape : Sv) (sk : Skeleton) (v : V) : Bool := Id.run do
  let nil : Cube := ⟨[], []⟩
  let .ok σ := fitting nil shape (.val v) (Array.replicate sk.doms.size none) | return false
  let some cells := (seating nil sk.doms.toList σ).mapM id | return false
  return nil.seats cells ⟨sk.doms.toList, sk.facts.toList⟩ && nil.fits cells shape (.val v)

/-- Check the declared-invariant writer and the size reported to the automatic proposer. -/
def checkModel (dump file model : String) (alsoDefault : Bool := true) : IO Unit := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c init false
  let (env, t) ← IO.ofExcept (Make.stateType g model)
  let .ok (next, none) := c.base.look v | throw (.userError s!"{file}::{model} failed at init")
  let (_, layout) := (Request.shape env 128 t).run {}
  let o : Options := { seq := 8, ints := 8 }
  let proposed := max 8 layout.listed
  for cap in (if alsoDefault then [o.cap, proposed].eraseDups else [proposed]) do
    let (shape, sk) ← IO.ofExcept ((skeleton env cap o.span o.seq o.ints t v "s").run {})
    unless !next.isEmpty && (v :: next).all (fits shape sk) do
      throw (.userError s!"{file}::{model} failed to fit the start and its successors at cap {cap}")
  if layout.wide then throw (.userError s!"the proposer refuses {file}::{model}")
  IO.println s!"{file}::{model} fits the start and {next.length} successors"

end CheckSkeleton
