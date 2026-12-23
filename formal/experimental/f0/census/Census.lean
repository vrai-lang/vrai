import MapRead
import Surface.Json

open SourceSem Surface

-- Diagnostics only, after the actual reader has returned none. Stop on
-- unrecognized shapes so a new refusal cannot silently inherit a label.
private def explain (c : Ctx) (starts : List Val) : String × String := Id.run do
  let some l := TupleProof.schema c.frame | do
    for f in c.frame.state.fields do
      match f.ty with
      | .mk (.path ⟨[name],_⟩ (_ :: _)) _ => return ("field type: " ++ name.text, f.name.text)
      | _ => pure ()
    return ("unknown", "layout")
  if starts.isEmpty || starts.length > TupleProof.maxStarts then
    return ("initial record count", toString starts.length)
  if (TupleProof.encodeStarts l starts).isNone then return ("unknown", "initial value")
  if (TupleProof.requests l c).isNone then return ("unknown", "predicate")
  let .mk [] (.mk k _) _ := c.frame.next.body | return ("unknown", "next block")
  match k with
  | .match_ .. => return ("next match", c.frame.next.name.text)
  | .any [] (.arms arms) =>
    for (a,i) in arms.zipIdx do
      if (TupleProof.rule l c a).isNone then
        let .mk (.block (.mk [.let_ _ none e _] _ _)) _ := a | return ("unknown", "arm")
        let .ok _ := eval budget c ⟨[],none,[]⟩ e | return ("non-closed local", s!"arm {i}")
        return ("unknown", "local")
    return ("unknown", "actions")
  | _ => return ("unknown", "extract")

private def classify (g : Graph) (m : String) : String × String :=
  if (TupleProof.read g m none).isSome || (TupleProof.FiniteMap.readMap g m).isSome then ("admitted", "") else
  match load g m with
  | .gap (.frame why) => ("frame: " ++ why, "")
  | .gap (.name n) => ("name: " ++ n, "")
  | .gap (.construct why s) => ("construct: " ++ why, s!"{s.lo}..{s.hi}")
  | .gap .fuel => ("fuel", "")
  | .stop _ => ("unknown", "load stop")
  | .ready c starts => explain c starts

-- This scan selects proof jobs. It never certifies a model.
#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let (reason, detail) := classify g m
      IO.println s!"ROW\t{g.entry}\t{m}\t{reason}\t{detail}"
