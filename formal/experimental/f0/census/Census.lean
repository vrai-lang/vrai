import TupleRead
import Surface.Json

open SourceSem Surface

-- Diagnostics only, after the actual reader has returned none. Stop on
-- unrecognized shapes so a new refusal cannot silently inherit a label.
private def explain (c : Ctx) (starts : List Val) : String × String := Id.run do
  let l := c.frame.state.fields.map (·.name.text)
  if l.isEmpty || l.eraseDups.length != l.length then return ("layout", "")
  if starts.isEmpty || starts.length > TupleProof.maxStarts then
    return ("initial record count", toString starts.length)
  for v in starts do
    let .record owner names vs := v | return ("initial layout", "")
    if owner != c.frame.state.name.text || names != l || vs.toList.length != l.length then
      return ("initial layout", "")
    for (name,x) in l.zip vs.toList do
      match x with
      | .int _ => pure ()
      | .map .. => return ("initial map", name)
      | .seq .. => return ("initial sequence", name)
      | .atom .. => return ("initial atom", name)
      | _ => return ("unknown", name)
  let fs := c.frame.state.fields
  if fs.length > 1 then
    for f in fs do
      if typeName? f.ty != some "Int" then
        let .mk (.range ..) _ := f.ty | return ("unknown", f.name.text)
        return ("tuple range", f.name.text)
  if fs.all (fun f => typeName? f.ty == some "Int") && c.frame.requests.isEmpty then
    let .mk [] (.mk (.match_ ..) _) _ := c.frame.next.body | return ("unknown", "next")
    return ("next match", c.frame.next.name.text)
  return ("unknown", "extract")

private def classify (g : Graph) (m : String) : String × String :=
  if (TupleProof.read g m none).isSome then ("admitted", "") else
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
