import ProgressGuard
import SymHint

/-!
# Guessing an invariant from the starts of a conditional property

Untrusted. For each cell independently, collect the possible values in the
qualifying starts, then widen with the successors until the domains stop
changing. A finite domain can only gain values. An integer cell keeps a
constant until another value is possible. This discards correlations.
The proof writer checks the result afresh.
-/

namespace F0.V11.Sym.Make
open F0.V11.Progress (Admission Duty coreAt admitsStart oneGoal)

instance : Enc Admission := ⟨fun
  | .except t => at_ 0 [enc t]
  | .inside t => at_ 1 [enc t]⟩

def admitWeight : Admission → Nat
  | .except t => 3 + Total.weight t
  | .inside t => 3 + Case.weight Land.weight t

/-- The same split of the premise for discovery and for the certificate. -/
private partial def qualified {α} (premise : Option (Form Nat)) (skip : Total → α)
    (take : Ctx → Sv → Make α) (x : Ctx) (s : Sv) : Make (Case α) := do
  if let some p := premise then
    let e := coreAt 0 p
    match (sev ((← job).T .steps) x.cube budget [s] e).bind (Sv.truth x.cube) with
    | .ok false => return .leaf (skip .leaf)
    | .ok true => pure ()
    | .need w =>
      if let some (m, kids) ← narrowed x [w] then
        return ← .move m <$> kids.mapM fun (y, dead) => match dead with
          | some d => pure (.move d [])
          | none => qualified premise skip take y s
    | .fault => pure ()
  return .leaf (← take x s)

def admitting (d : Duty) : Goal Admission where
  land := qualified d.given .except (fun x s => .inside <$> landing none x s)
  weight := admitWeight
  holds := fun x s t => do
    let j ← job
    return oneGoal j.T (admitsStart j.c j.h d (← j.frames.get).toList) x s t

private def values (c : Cube) (s : Sv) : Option (List V) := do
  if let some v := s.known c then return [v]
  let .cell i := s | none
  let .fin vs ← nth c.doms i | none
  return vs

private def widen (base current : Dom) (c : Cube) (s : Option Sv) : Dom := Id.run do
  let .fin old := current | return current
  let some vs := s.bind (values c) | return base
  match base with
  | .fin all => return .fin (all.filter fun v => mem v old || mem v vs)
  | .int =>
    match toSet (old ++ vs) with
    | [.int z] => return .fin [.int z]
    | _ => return .int
  | _ => return base

private def collect (base : List Dom) (found : IO.Ref (List Dom)) (x : Ctx) (s : Sv) : Make Unit := do
  let .ok cells := fitting x.cube (← job).h.shape s (Array.replicate base.length none)
    | stop "cannot read the cells of a conditional invariant" x
  found.modify fun ds =>
    ((base.zip ds).zip cells.toList).map fun ((d, old), cell) => widen d old x.cube cell

private def gathering (base : List Dom) (found : IO.Ref (List Dom)) (premise : Option (Form Nat)) : Goal Unit where
  land := qualified premise (fun _ => ()) (collect base found)
  weight := fun _ => 1
  holds := fun _ _ _ => pure false

def guardCube (i : Nat) (d : Duty) : Make Cube := do
  let j ← job
  let base := j.h.cube.doms
  let found ← IO.mkRef (base.map fun | .fin _ | .int => .fin [] | dom => dom)
  let _ ← acting (gathering base found d.given) nothing [] budget [] (.call i [])
  -- Each strict widening adds a finite value or takes an integer from
  -- empty to constant or from constant to unrestricted.
  let height := base.foldl (fun n dom => n + match dom with
    | .fin vs => vs.length | .int => 2 | _ => 0) 1
  for _ in [:height] do
    let doms ← found.get
    let a := { j.h with cube := { j.h.cube with doms } }
    let _ ← withReader (fun k => { k with h := a }) <|
      acting (gathering base found none) (source j.c a) [] budget [a.shape] (.call j.c.base.next [.var 0])
    if enc (← found.get) == enc doms then return a.cube
  stop "the conditional invariant did not stabilize" (source j.c j.h)

end F0.V11.Sym.Make
