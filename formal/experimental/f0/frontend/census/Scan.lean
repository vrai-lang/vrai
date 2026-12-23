import Admission
import MapRead
import Surface.Json

open SourceSem Surface Frontend

def classify (g : Graph) (m : String) : String × String × String :=
  match project g m with
  | .error why => ("refused",why,"-")
  | .ok p =>
    let keys := p.metadata.excluded.filterMap fun
      | (.set k _ _,i) => some s!"{k.text}@{i}"
      | _ => none
    let note := if keys.isEmpty then "-" else String.intercalate "," keys
    match load p.graph m with
    | .gap (.frame why) => ("gap","frame: " ++ why,note)
    | .gap (.name n) => ("gap","name: " ++ n,note)
    | .gap (.construct why _) => ("gap","construct: " ++ why,note)
    | .gap .fuel => ("gap","fuel",note)
    | .stop _ => ("stop","load stop",note)
    | .ready .. =>
      if (TupleProof.read p.graph m none).isSome || (TupleProof.FiniteMap.readMap p.graph m).isSome
      then ("admitted","-",note) else ("loaded","tuple extraction",note)

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let (stage,reason,note) := classify g m
      IO.println s!"ROW\t{g.entry}\t{m}\t{stage}\t{reason}\t{note}"
