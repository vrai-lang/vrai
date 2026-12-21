import ScaleInput

/- Executable diagnostics only. Always call the unchanged decoder first.
   Do not import this file in the packet or any proof module. -/
namespace F0029.RustSearch.Scale
open SpockIR

private def measure {α : Type} (work : Unit → α) : IO (α × Nat) := do
  let beginTime ← IO.monoNanosNow
  let result := work ()
  let endTime ← IO.monoNanosNow
  return (result, endTime - beginTime)

-- Comparison ignores nominal identity. Resolve collisions structurally.
private def buckets (xs : List Val) : Bool := Id.run do
  let mut t : Std.TreeMap Val (List Val) compare := {}
  for x in xs do
    let ys := (t.get? x).getD []
    if ys.any (Val.eqB x) then return false
    t := t.insert x (x :: ys)
  return true

private def profile : IO Unit := do
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "rust-run.json"))
  let (decoded, t) ← measure fun _ => decode raw
  let p ← IO.ofExcept decoded
  let .closure xs := p.answer | throw <| IO.userError "expected closure"
  let (faster, aTime) ← measure fun _ => specialized.val raw
  let .ok fast := faster | throw <| IO.userError "specialized decoder refused"
  let .closure ys := fast.answer | throw <| IO.userError "wrong answer"
  unless xs.length == ys.length && (xs.zip ys).all (fun pair => Val.eqB pair.1 pair.2) do
    throw <| IO.userError "row mismatch"
  let (ok, u) ← measure fun _ => decide xs.Nodup
  let (same, v) ← measure fun _ => buckets xs
  let a := Val.atom 3 0
  let b := Val.atom 4 0
  unless ok && same && buckets [a,b] && !buckets [a,b,a] do
    throw <| IO.userError "bad structural duplicate result"
  let w : Wire ← IO.ofExcept (Lean.fromJson? raw)
  let z :: _ :: zs := w.cover | throw <| IO.userError "need two rows"
  let bad := Lean.toJson { w with cover := z :: z :: zs }
  let .error "invalid cover count or duplicates" := decode bad
    | throw <| IO.userError "missing count-preserving duplicate refusal"
  let .error "invalid cover count or duplicates" := specialized.val bad
    | throw <| IO.userError "missing specialized duplicate refusal"
  IO.println s!"SPECIALIZED {xs.length} {aTime} duplicate-rejected"
  let x :: _ :: rest := xs | throw <| IO.userError "missing decoded rows"
  if buckets (x :: x :: rest) then throw <| IO.userError "accepted duplicate"
  IO.println s!"UNIQUE {xs.length} {t} {u} {v} rejected"

run_cmd do profile
end F0029.RustSearch.Scale
