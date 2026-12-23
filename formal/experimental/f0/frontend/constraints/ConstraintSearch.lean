import ConstraintData
import BoundSearch

/-! Untrusted breadth-first search. No proof imports this module. A gap, a
fault or a failing excluded state ends it without a candidate. -/

namespace F0.Constrained
open Lean SourceSem SourceDraft
open Frontend.BoundFinite (describe)

structure Found where
  starts : List (Option Val)
  states : Array Val
  next : Array (List (Option Val))
  trace : Option (List Val × Failure)

private def side (c : Base) (r : Val → Res Bool) (v : Val) : Except String (Option Val) := do
  match r v with
  | .ok true => return some v
  | .ok false => match invariants c v with
    | .ok none => return none
    | .ok (some f) => throw s!"excluded state fails {(toJson f).compress}"
    | .gap g => throw ("unsupported: " ++ describe g)
    | .fault => throw "diagnostic drift"
  | .gap g => throw ("unsupported: constraint " ++ describe g)
  | .fault => throw "constraint fault"

def search (c : Context) (limit : Nat) : Except String Found := do
  let ks := c.filters
  let starts ← c.base.starts.mapM (side c.base (stateIn ks))
  let mut states : Array Val := #[]
  let mut parent : Array (Option Nat) := #[]
  let mut next := #[]
  for v in starts.filterMap id do
    unless states.contains v do
      states := states.push v
      parent := parent.push none
  if states.isEmpty then throw "no admitted start"
  let mut i := 0
  while i < states.size do
    let v := states[i]!
    match diagnostic c.base v with
    | .gap g => throw ("unsupported: " ++ describe g)
    | .fault => throw "diagnostic drift"
    | .ok (some f) =>
      unless certain f do throw s!"unconfirmed fault {(toJson f).compress}"
      let mut tr := []
      let mut at' := some i
      while at'.isSome do
        tr := tr ++ [states[at'.get!]!]
        at' := parent[at'.get!]!
      return ⟨[],states,next,some (tr,f)⟩
    | .ok none => pure ()
    let row ← (edges c.base v).mapM (side c.base (edgeIn ks v))
    for w in row.filterMap id do
      unless states.contains w do
        states := states.push w
        parent := parent.push (some i)
    if states.size > limit then throw "limit: state count"
    next := next.push row
    i := i+1
  return ⟨starts,states,next,none⟩

def groups {α} (n : Nat) (xs : List α) : List (List α) :=
  (List.range ((xs.length + n - 1) / n)).map fun i => (xs.drop (i*n)).take n

/-- Write the witness, the start hints and one hint file per group. -/
def propose (model : String) (limit size : Nat) : IO Unit := do
  let g ← Frontend.BoundFinite.input
  let c ← match read g model with
    | .ok c => pure c
    | .error (.admission e) => throw (IO.userError s!"refused: {e}")
    | .error (.gap e) => throw (IO.userError s!"unsupported: {describe e}")
    | .error (.stop _) => throw (IO.userError "refused: initialization")
  let r ← IO.ofExcept (search c limit)
  let omitted := Frontend.Expanded.omitted c.base.plan
  let ks := c.filters.map (·.setting)
  let write := fun (name : String) (j : Json) => IO.FS.writeFile name j.compress
  match r.trace with
  | some (tr,f) =>
    write "candidate.json" (toJson (⟨policy,omitted,ks,[tr],some f⟩ : Witness))
    IO.println s!"FOUND violation {tr.length} 1"
  | none =>
    let hint : Option Val → Hint := Option.map fun v =>
      let i := (r.states.findIdx? (· = v)).getD 0
      (i / size, i % size)
    let table := groups size r.states.toList
    write "candidate.json" (toJson (⟨policy,omitted,ks,table,none⟩ : Witness))
    write "starts.json" (toJson (r.starts.map hint))
    for (hs,k) in (groups size r.next.toList).zipIdx do
      write s!"hints{k}.json" (toJson (hs.map (·.map hint)))
    IO.println s!"FOUND safe {r.states.size} {table.length}"

end F0.Constrained

def main (args : List String) : IO UInt32 := do
  let [model,limit,size] := args | return 2
  F0.Constrained.propose model limit.toNat! size.toNat!
  return 0
