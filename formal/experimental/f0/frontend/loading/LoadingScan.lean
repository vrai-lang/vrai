import LoadingStart
import Surface.Json
open Surface SourceSem F0.Loading

def reason : Loaded → String
  | .ready _ [] => "empty"
  | .ready .. => "ready"
  | .stop _ => "stop"
  | .gap (.construct s _) => "construct: " ++ s
  | .gap (.frame s) => "frame: " ++ s
  | .gap (.name s) => "name: " ++ s
  | .gap .fuel => "fuel"

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let result := read g m
      let (why,n,count) := match result with
        | .error e => (e,0,0)
        | .ok (p,l) => (reason l,p.pending.length,match l with
            | .ready _ xs => xs.length
            | _ => 0)
      let mut old := "refused"
      if let .ok p := Frontend.Integrated.read g m then
        let before := load p.graph m
        old := reason before
        if let .ready _ xs := before then
          let .ok (_, .ready _ ys) := result | throw (IO.userError s!"lost {g.entry}::{m}")
          unless xs = ys do throw (IO.userError s!"start drift {g.entry}::{m}")
      IO.println s!"ROW\t{g.entry}\t{m}\t{why}\t{n}\t{count}\t{old}"
