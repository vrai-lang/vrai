import SemCheck
import Surface.Json

/- Executable selection screen only. No proof module imports the survey. -/
namespace SourceSem.Chunks.Survey

def reason : Gap → String
  | .construct r _ => r
  | .name t => s!"name {t}"
  | .frame t => s!"frame {t}"
  | .fuel => "fuel"

def inspect (g : Surface.Graph) (m : String) : String :=
  match load g m with
  | .ready ctx (v :: _) =>
    match diagnose ctx v with
    | .gap r => "initial diagnosis: " ++ reason r
    | .fault => "initial fault"
    | .ok (some _) => "initial failure"
    | .ok none =>
      let s := reach g m 640
      s!"{s.length} coverage {checkSafe g m s}"
  | .gap r => "load: " ++ reason r
  | _ => "stopped"

def survey : IO Unit := do
  let mut rows := ""
  for line in ← IO.FS.lines "catalog.ndjson" do
    let .ok j := Lean.Json.parse line | throw (IO.userError "malformed export")
    if let .ok err := j.getObjVal? "error" then
      IO.println s!"unavailable export {err.compress}"
      continue
    match Surface.decodeGraph j with
    | .error e => throw (IO.userError e)
    | .ok g =>
      for m in g.models do
        rows := rows ++ s!"{g.entry}\t{m}\t{inspect g m}\n"
  IO.FS.writeFile "survey.tsv" rows

#eval survey
end SourceSem.Chunks.Survey
