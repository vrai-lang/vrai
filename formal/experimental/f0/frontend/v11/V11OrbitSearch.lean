import V11OrbitQuote
import V11Search

/-!
# Untrusted search over representatives

Explores one representative of each orbit, breadth first, with `lookO`, and writes the certificate that
`V11OrbitCert` checks. No proof may import this module: `V11OrbitAudit` rejects a root that
does.
-/

namespace F0.V11.OrbitSearch
open SourceSem (Failure Gap Res)
open F0.V11.Search (describe gapText scopeText)

/-- The least renaming of a state, and a permutation that makes it. -/
def least (G : Group) (s : Shape) (v : V) : V × List Nat :=
  G.elems.foldl (fun (w, τ) σ =>
    let u := s.ren (act σ) v
    if V.cmp u w == .lt then (u, σ) else (w, τ)) (v, List.range G.size)

/-- For each representative: the one before it with the permutation of the step, and its own moves. -/
structure Entry where
  parent : Option V
  perm : List Nat
  moves : List (List Nat) := []

abbrev Seen := Std.TreeMap V Entry V.cmp

inductive Found where
  | closed (seen : Seen)
  | failed (hops : List Hop) (failure : Failure)
  | gap (why : Gap) (at_ : V)
  | large (seen : Nat)

instance : Inhabited Found := ⟨.large 0⟩

partial def hopsOf (seen : Seen) (v : V) : List Hop :=
  match seen.get? v with
  | some e => ⟨v, e.perm⟩ :: (e.parent.map (hopsOf seen)).getD []
  | none => []

/-- Name the representative of each state, and note the new ones. -/
def sift (G : Group) (s : Shape) (from_ : Option V) (seen : Seen) (next : List V) (ws : List V) :
    List (List Nat) × List V × Seen :=
  let (moves, next, seen) := ws.foldl (fun (moves, next, seen) w =>
    let (r, σ) := least G s w
    if seen.contains r then (σ :: moves, next, seen)
    else (σ :: moves, r :: next, seen.insert r { parent := from_, perm := σ })) ([], next, seen)
  (moves.reverse, next, seen)

/-- `limit` bounds the representatives here. The kernel bounds the concrete states. -/
partial def bfs (G : Group) (p : Program) (s : Shape) (limit : Nat) : List V → List V → Seen → Found
  | [], [], seen => .closed seen
  | [], next, seen => bfs G p s limit next.reverse [] seen
  | v :: rest, next, seen =>
    if seen.size > limit then .large seen.size else
    match lookO G p s v with
    | .gap g => .gap g v
    | .fault => .gap (.frame "look") v
    | .ok (_, some f) => .failed (hopsOf seen v) f
    | .ok (ws, none) =>
      let (moves, next, seen) := sift G s (some v) seen next ws
      bfs G p s limit rest next (seen.modify v ({ · with moves }))

/-- `graph model limit` writes `orbit.json`. It prints one line, and exits with 0 only if it wrote a
certificate. The counts are the representatives and the concrete states of their orbits. -/
def main (args : List String) : IO UInt32 := do
  let [graph, model, limit] := args | throw (.userError "usage: graph model limit")
  let o ← match readO (← graphFile graph) model with
    | .ok o => pure o
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  let (p, s, G) := (o.context.base, o.shape, Group.of o.size)
  IO.println s!"scope\t{scopeText p.scope}\t{p.starts.length}"
  IO.println s!"symmetry\t{o.symmetry.type}@{o.symmetry.position}\t{o.size}"
  unless closedStarts G p s do IO.println "gap\ta renaming of a start is no start"; return 1
  let write := fun (c : OrbitCertificate) => IO.FS.writeFile "orbit.json" (c.toJson.compress ++ "\n")
  let (starts, next, seen) := sift G s none ∅ [] p.starts
  match bfs G p s limit.toNat! next.reverse [] seen with
  | .closed seen =>
    let reps := seen.toList.map fun (v, e) => (v, e.moves)
    let count := concrete G s (buildReps reps)
    write { model, failure := none, starts, reps, count }
    IO.println s!"safe\t{reps.length}\t{count}"; return 0
  | .failed hops f =>
    let trace := lift o.size s hops
    write { model, failure := some f, hops, trace }
    IO.println s!"violation\t{hops.length}"; return 0
  | .gap g _ => IO.println s!"gap\t{gapText g}"; return 1
  | .large n => IO.println s!"large\t{n}"; return 1

end F0.V11.OrbitSearch
