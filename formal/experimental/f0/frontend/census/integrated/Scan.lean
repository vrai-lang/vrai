import TupleEnum
import Integrated
import MapRead
import Surface.Json

open SourceSem Surface Frontend

-- Diagnose only after *both* actual extractors refused.
private def tupleGap (c : Ctx) (starts : List Val) : String := Id.run do
  let some l := TupleProof.schema c.frame | do
    for f in c.frame.state.fields do
      match f.ty with
      | .mk (.range a b inc) _ =>
        let .ok .. := boundOf a b inc | return "field range"
      | .mk (.path ⟨[n],_⟩ args) _ =>
        if !args.isEmpty || (n.text != "Int" && (TupleProof.domainMembers c.frame n.text).isNone)
        then return "field " ++ n.text
      | _ => return "non-path field"
    return "field names"
  if starts.length > TupleProof.maxStarts then return "start count"
  if (TupleProof.encodeStarts l starts).isNone then return "initial encoding"
  if (TupleProof.requests l c).isNone then return "requested predicate"
  let .mk [] (.mk k _) _ := c.frame.next.body | return "next statements"
  match k with
  | .match_ .. => return "next match"
  | .any [] (.arms arms) =>
    for e in arms do
      if (TupleProof.rule l c e).isNone then
        match e with
        | .mk (.block (.mk (.let_ .. :: _) _ _)) _ => return "choice arm with local"
        | .mk (.method ..) _ => return "choice method"
        | _ => return "choice arm"
    return "unclassified choice"
  | .any .. => return "quantified choice"
  | _ => return "next rule"

private def mapGap (c : Ctx) (starts : List Val) : String :=
  match TupleProof.FiniteMap.initial c starts with
  | none => if (TupleProof.FiniteMap.schema c).isNone then "schema" else "initial encoding"
  | some (s,_) =>
    if c.frame.deadlock.enabled then "deadlock"
    else if !s.checked c then "layout"
    else "predicate or action"

def classify (g : Graph) (m : String) : String × String × String :=
  match Integrated.read g m with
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
    | .ready c starts =>
      if (TupleProof.read p.graph m none).isSome || (TupleProof.FiniteMap.readMap p.graph m).isSome
      then ("admitted","-",note)
      else if (TupleProof.Dispatch.read p.graph m).isSome then ("admitted","dispatch",note)
      else ("loaded","tuple: " ++ tupleGap c starts ++ " / map: " ++ mapGap c starts,note)

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let (stage,reason,note) := classify g m
      IO.println s!"ROW\t{g.entry}\t{m}\t{stage}\t{reason}\t{note}"
