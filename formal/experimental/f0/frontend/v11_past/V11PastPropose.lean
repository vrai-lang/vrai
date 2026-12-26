import V11PastBind
import SymHint

/-! Untrusted search. Only the requested source supplies the model, predicates and
candidate values. The replay imports neither this module nor SymHint. -/

namespace F0.V11.PastInduct.Propose
open Sym Sym.Make

instance : Enc Proof := ⟨fun p => at_ 0 [enc p.guard, enc p.start, enc p.stay, enc p.step]⟩

def splitGoal (ev : Sv → Cube → Sx Bool) : Goal Unit where
  weight := fun _ => 1
  land := fun x s => do
    let some t ← casesUpTo (← job).limit (ev s) x | stop "past obligation" x
    return t
  holds := fun x s t => do
    return Case.check (← job).T (fun y _ => passes (ev s y.cube)) deep x t

def onPair (j : JudgedP) (g : Guard) (f : Past Nat) (p : Sv) (c : Cube) : Sx Bool :=
  match p.fields c with
  | some (_, [a, b]) => transition j g f a b c
  | _ => .need .stuck

def attempt (i : Nat) (j : JudgedP) (f : Past Nat) (g : Guard) : Make Proof := do
  let k ← job
  let x := source k.c k.h
  let start ← (acting (splitGoal (beginAt j g f)) nothing [] budget [] (.call i [])).run { k with phase := "start" }
  let stay ← (splitGoal (stutter j g f)).land x k.h.shape
  let step ← acting (splitGoal (onPair j g f)) x [] (budget + 1) [k.h.shape] (paired k.c.base.next)
  return ⟨g, start, stay, step⟩

/-- For a finite field, try singletons and pairs, and their complements.
The candidates come from the symbolic domain, never from reachable states. -/
def groups (vs : List V) : List (List V) :=
  let singles := vs.map fun x => [x]
  if vs.length ≤ 3 then singles else
    singles ++ vs.zipIdx.flatMap fun (x, i) => (vs.drop (i + 1)).map fun y => [x, y]

def guards (h : Hint) (f : Past Nat) : List Guard :=
  none :: match h.shape.fields h.cube, f with
    | some (_, fields), .implies .. => fields.zipIdx.flatMap fun (s, i) => Id.run do
      let .cell k := s | return []
      let some (.fin vs) := nth h.cube.doms k | return []
      unless vs.all (fun v => v matches .bool _ | .con _ []) do return []
      return (groups vs).flatMap fun xs => [some (i, xs, false), some (i, xs, true)]
    | _, _ => []

def propose (k : Job) (i : Nat) (j : JudgedP) : IO (Option Proof) := do
  let .always f := j.form | return none
  for g in guards k.h f do
    k.failed.set none
    try
      let p ← (attempt i j f g).run k
      if verify k.c k.h i j p then return some p
    catch e =>
      if (← k.failed.get).isNone then throw e
  return none

/-- Integer cells otherwise admit values outside the machine range even on
an unchanged copy. These are proposed facts, checked at all starts and steps. -/
def machineRange (sk : Skeleton) : Skeleton :=
  let facts := sk.doms.toList.zipIdx.flatMap fun (d, i) => match d with
    | .int => [(⟨lowest true 64, [(-1, i)]⟩ : Atom), ⟨-(highest true 64), [(1, i)]⟩]
    | _ => []
  { sk with facts := sk.facts ++ facts.toArray }

def history (graph : Surface.Graph) (model : String) (i : Nat) (k : Job) :
    IO (List (String × Lean.Json)) := do
  let .ok js := timely graph model | throw (.userError "cannot read properties")
  if js.isEmpty then throw (.userError "no past requests")
  let ps ← js.mapM (propose k i)
  let made := ps.filterMap id
  IO.println s!"past proposals {made.length}/{js.length}"
  return [("proofs", enc made)]

/-- Both arguments of the ordinary writer that name a source are the requested source. -/
def run (args : List String) : IO UInt32 := do
  let path :: model :: out :: options := args | throw (.userError "expected graph model output")
  writeWith machineRange history (path :: model :: path :: model :: out :: options)

end F0.V11.PastInduct.Propose
