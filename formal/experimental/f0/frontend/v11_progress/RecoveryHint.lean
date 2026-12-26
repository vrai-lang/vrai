import RecoveryTask
import FilterHint

namespace F0.V11.Sym.Make
open Lean
open F0.V11.Progress (on)
open F0.V11.Progress.Recovery (Permit fall)

instance : Enc Permit := ⟨fun
  | .direct t => at_ 0 [enc t]
  | .via ps ts lt => at_ 1 [enc ps, enc ts, enc lt]⟩

def permitWeight : Permit → Nat
  | .direct ts => 3 + weights (ts.getD [])
  | .via ps ts lt => 3 + ps.length + weights ts + Total.weight lt

/-- Guess a backlog from collection lengths and integer cells. Each counter
contributes the difference from the total length. One more copy of the
length rewards shrinking the collection even if the counters reset. -/
def backlog (h : Hint) : Prog := Id.run do
  let mut lengths := []
  let mut counters := []
  let int := fun i => match nth h.cube.doms i with | some .int => true | _ => false
  if let .con _ fields := h.shape then
    for (s, i) in fields.zipIdx do
      let at_ := Core.op (.proj i) [.var 0]
      match s with
      | .pick .. => lengths := Core.op .len [at_] :: lengths
      | .cell j => if int j then counters := at_ :: counters
      | .list rows =>
        for row in rows do
          if let .con _ [.val key, .cell j] := row then
            if int j then counters := Core.op .get [at_, .lit key] :: counters
      | _ => pure ()
  let sum := fun (xs : List Core) => xs.foldl (fun a b => Core.op (.arith .add true 64) [a,b]) (.lit (.int 0))
  let times := Core.op (.arith .mul true 64) [.lit (.int (counters.length + 1)), sum lengths]
  return ⟨[.op (.arith .sub true 64) [times, sum counters]], [], []⟩

private def passed (c : Context) (x : Ctx) (s : Sv) : Make (Option (List Total)) := do
  let mut ts := []
  for k in c.filters do
    let some t ← total .steps (some true) x budget [s] (on k.pred 0) | return none
    ts := t :: ts
  return some ts.reverse

partial def recover (c : Context) (q : Prog) (x : Ctx) (p : Sv) : Make (Case Permit) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf (.direct none)
  if let some ts ← passed c x s then return .leaf (.direct (some ts))
  let wants ← IO.mkRef (needs same)
  let permitted := fun (w : Sv) => c.filters.foldl (fun ok k => ok.bind fun b =>
    if !b then .ok false else (sev c.base.prog x.cube budget [w] (on k.pred 0)).bind (Sv.truth x.cube)) (.ok true : Sx Bool)
  let less := fun w => ((sev q x.cube budget [a, w] fall).bind (Sv.truth x.cube)).bind fun b =>
    if b then permitted w else .ok false
  if let some ps ← path c.base.prog x.cube wants (← IO.mkRef 100000) less [] budget [a] (.call c.base.next [.var 0]) then
    if let some w := follow c.base.prog x.cube deep [] budget [a] (.call c.base.next [.var 0]) ps then
      if let some ts ← passed c x w then return .leaf (.via ps ts .leaf)
  onward "no admitted service or decreasing detour" x (← wants.get) (recover c q · p)

end F0.V11.Sym.Make
