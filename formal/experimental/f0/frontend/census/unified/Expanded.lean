import LoadingStart
import SemSystemV2
import TupleEnum
import Surface.Json

open SourceSem Surface

def diagnosis : Loaded → String
  | .ready _ [] => "empty"
  | .ready .. => "ready"
  | .stop _ => "stop"
  | .gap (.construct s _) => "construct: " ++ s
  | .gap (.frame s) => "frame: " ++ s
  | .gap (.name s) => "name: " ++ s
  | .gap .fuel => "fuel"

-- Run all extraction strategies on the expanded context, even if the
-- frozen graph reader cannot construct that context.
def extract (g : Graph) (m : String) (c : Ctx) (xs : List Val) : String :=
  if (TupleProof.extract c xs none).isSome then "tuple"
  else if (TupleProof.FiniteMap.plan c xs).isSome then "map"
  else if (TupleProof.Dispatch.read g m).isSome then "dispatch"
  else "unsupported"

def pending (r : F0.Loading.Pending) : String :=
  let path := fun (p : Path) => String.intercalate "::" (p.segments.map (·.text))
  s!"refines@{r.position}:{path r.request.spec}:{path r.request.map}"

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let result : Except String (F0.Loading.Plan × Loaded) := F0.Loading.read g m
      let mut old := false
      if let .ok p := Frontend.Integrated.read g m then
        if let .ready _ xs := load p.graph m then
          let .ok (_, .ready _ ys) := result | throw (IO.userError "lost load")
          unless xs = ys do throw (IO.userError "ordered starts changed")
          old := true
      let (stage,why,notes,refs,num,engine,v2) := match result with
        | .error why => ("refused",why,[],[],0,"-","-")
        | .ok (p,l) =>
          let notes := p.view.metadata.excluded.map fun (z : ModelEntry × Nat) => match z with
            | (ModelEntry.set k _ _,i) => s!"{k.text}@{i}"
            | (_,i) => s!"?@{i}"
          let refs := p.pending.map pending
          match l with
          | .ready c (x::xs) =>
            let v2 := match SemSystemV2.lower p.view.graph m with
              | none => "match admission"
              | some d => diagnosis (load d m)
            (if old then "prior" else "new","-",notes,refs,xs.length+1,
              extract p.view.graph m c (x::xs),v2)
          | _ => ("gap",diagnosis l,notes,refs,0,"-","-")
      let join := fun (ss : List String) => if ss.isEmpty then "-" else String.intercalate "," ss
      IO.println s!"ROW\t{g.entry}\t{m}\t{stage}\t{why}\t{join notes}\t{join refs}\t{num}\t{engine}\t{v2}"
