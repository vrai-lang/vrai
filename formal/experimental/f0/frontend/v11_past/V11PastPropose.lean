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

/-- Try the root alone first. For an implication also try requiring the right cell
when an individual finite field has left its initial value, or still has it. -/
def guards (v : V) (f : Past Nat) : List Guard :=
  none :: match v, f with
    | .con _ fields, .implies .. => fields.zipIdx.flatMap fun (x, i) =>
      match x with
      | .bool _ | .con _ [] => [some (i, x, false), some (i, x, true)]
      | _ => []
    | _, _ => []

def propose (k : Job) (i : Nat) (v : V) (j : JudgedP) : IO (Option Proof) := do
  let .always f := j.form | return none
  for g in guards v f do
    k.failed.set none
    try
      let p ← (attempt i j f g).run k
      if verify k.c k.h i j p then return some p
    catch e =>
      if (← k.failed.get).isNone then throw e
  return none

def runFor (path model out : String) : IO Unit := do
  let graph ← graphFile path
  let .ok js := timely graph model | throw (.userError "cannot read properties")
  if js.isEmpty then throw (.userError "no past requests")
  let c ← stubOf graph model
  let some i := Loads.initOf graph model | throw (.userError "no init")
  let opts : Sym.Make.Options := {}
  let (_, v) ← firstStart c i (opts.sets > 0)
  let (shape, sk) ← match do
      let (env, t) ← stateType graph model
      (skeleton env opts.cap opts.span opts.seq opts.ints t v "s").run { single := opts.single } with
    | .ok r => pure r
    | .error e => throw (.userError e)
  let (h, labels, _) := hintOf c.base c.base shape sk opts.marks
  let k : Job := { c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
                   known := ← IO.mkRef (Array.replicate h.preds.length none), limit := opts.limit
                   guards := opts.guards, fresh := opts.fresh, named := sk.fixed.toList, log := false
                   piece := opts.piece, judged := none, pin := opts.pin, phase := "past", failed := ← IO.mkRef none
                   own := opts.own, sets := opts.sets > 0, divided := ← IO.mkRef none }
  let ps ← js.mapM (propose k i v)
  let made := ps.filterMap id
  IO.println s!"past proposals {made.length}/{js.length}"
  IO.FS.writeFile out (Lean.Json.mkObj [("proofs", enc made)]).compress

end F0.V11.PastInduct.Propose

def main (args : List String) : IO Unit := do
  let [path, model, out] := args | throw (.userError "expected graph model output")
  F0.V11.PastInduct.Propose.runFor path model out
