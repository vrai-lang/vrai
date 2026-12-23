import V11Cert
import Std.Data.TreeMap

/-!
# Untrusted search

Explores a program breadth first and proposes a state set or a trace. Nothing here is imported
by a proof: `v11/audit` rejects a root that depends on this module.
-/

namespace F0.V11.Search
open SourceSem (Failure Gap Res)

inductive Found where
  | closed (states : List V)
  /-- Last state first. -/
  | failed (trace : List V) (failure : Failure) (seen : Nat)
  | gap (why : Gap) (at_ : V)
  | large (seen : Nat)

instance : Inhabited Found := ⟨.large 0⟩

abbrev Seen := Std.TreeMap V (Option V) V.cmp

partial def traceOf (seen : Seen) (v : V) : List V :=
  match (seen.get? v).join with
  | some w => v :: traceOf seen w
  | none => [v]

partial def bfs (p : Program) (limit : Nat) : List V → List V → Seen → Found
  | [], [], seen => .closed seen.keys
  | [], next, seen => bfs p limit next.reverse [] seen
  | v :: rest, next, seen =>
    if seen.size > limit then .large seen.size else
    match p.look v with
    | .gap g => .gap g v
    | .fault => .gap (.frame "look") v
    | .ok (_, some f) => .failed (traceOf seen v) f seen.size
    | .ok (ws, none) =>
      let (next, seen) := ws.foldl (fun (next, seen) w =>
        if seen.contains w then (next, seen) else (w :: next, seen.insert w (some v))) (next, seen)
      bfs p limit rest next seen

def explore (p : Program) (limit : Nat) : Found :=
  bfs p limit p.starts [] (p.starts.foldl (·.insert · none) ∅)

/-- Every state v1.0 reaches, in the order of embeddings, past failures as well. -/
partial def bfsOld (c : F0.Canonical.Context) (limit : Nat) :
    List SourceSem.Val → Std.TreeMap V SourceSem.Val V.cmp → Option (List SourceSem.Val)
  | [], seen => some seen.values
  | v :: rest, seen =>
    if seen.size > limit then none else
    match c.diagnostic v with
    | .ok _ =>
      let (rest, seen) := (c.edges v).foldl (fun (q, seen) w =>
        let k := embed w
        if seen.contains k then (q, seen) else (w :: q, seen.insert k w)) (rest, seen)
      bfsOld c limit rest seen
    | _ => none

def gapText : Gap → String
  | .fuel => "fuel"
  | .construct r s => s!"{r} at {s.lo}"
  | .name x => s!"unknown name {x}"
  | .frame w => w

def describe : Refusal → String
  | .admission e => s!"admission: {e}"
  | .gap g => s!"gap: {gapText g}"
  | .stop (.binding x _) => s!"stop: constant {x}"
  | .stop (.boundFault _) => "stop: bound"
  | .stop (.assumptionFalse i) => s!"stop: assumption {i} is false"
  | .stop (.assumptionFault i) => s!"stop: assumption {i} faults"
  | .stop .initFault => "stop: init faults"
  | .stop .emptyStart => "stop: no initial state"

/-- The spelling of the census ledger, so that the runner can compare the two. -/
def scopeText : F0.Canonical.Coverage → String
  | .full => "-"
  | .projected excluded pending =>
    let path := fun (p : List String) => String.intercalate "::" p
    String.intercalate "," (excluded.map (fun (k, i) => s!"{k}@{i}") ++
      pending.map fun (i, a, b) => s!"refines@{i}:{path a}:{path b}")

/-- `search <graph> <model> <limit>` writes `cert.json`, and `old.json` when v1.0 also closes
the model. It prints one tab-separated line and exits with 0 only if it wrote a certificate. -/
def main (args : List String) : IO UInt32 := do
  let [graph, model, limit] := args | throw (.userError "usage: graph model limit")
  let g ← graphFile graph
  let limit := limit.toNat!
  let p ← match F0.V11.read g model with
    | .ok p => pure p
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  IO.println s!"scope\t{scopeText p.scope}\t{p.starts.length}"
  if let .ok c := F0.Canonical.read g model then
    let start := c.starts.foldl (fun s v => s.insert (embed v) v) ∅
    if let some vs := bfsOld c limit c.starts start then
      IO.FS.writeFile "old.json" (Lean.Json.arr (vs.map valJson).toArray).compress
  let write := fun (c : Certificate) => IO.FS.writeFile "cert.json" (c.toJson.compress ++ "\n")
  let begin_ ← IO.monoMsNow
  let found := explore p limit
  match found with
  | .closed vs =>
    write ⟨model, none, vs⟩
    IO.println s!"safe\t{vs.length}\t{(← IO.monoMsNow) - begin_}"; return 0
  | .failed tr f _ =>
    write ⟨model, some f, tr⟩
    IO.println s!"violation\t{tr.length}\t{(← IO.monoMsNow) - begin_}"; return 0
  | .gap g _ => IO.println s!"gap\t{gapText g}"; return 1
  | .large n => IO.println s!"large\t{n}"; return 1

end F0.V11.Search
