import Lean.Elab.Import

/-! Stage from the pinned parser's import graph. No project imports here. -/
open Lean System

private def imports (file text : String) : IO (Array Name) := do
  let (deps, _, messages) ← Elab.parseImports text (some file)
  if messages.hasErrors then throw <| IO.userError s!"invalid header in {file}"
  return deps.map (·.module)

private partial def stage (out stdlib : FilePath) (roots : List FilePath)
    (order : IO.FS.Handle) (m : Name) : IO Unit := do
  let rel := m.toString.replace "." "/"
  unless !rel.isEmpty && rel.toList.all (fun c => c.isAlphanum || c == '_' || c == '/') &&
      rel.replace "/" "." == m.toString && m.toString.toName == m do
    throw <| IO.userError s!"unsupported module name {m}"
  let target := modToFilePath (out / "src") m "lean"
  if ← target.pathExists then return
  let candidates ← (roots.map fun r => modToFilePath r m "lean").filterM (·.pathExists)
  if [`Init, `Lean, `Std].any (·.isPrefixOf m) then
    unless candidates.isEmpty do throw <| IO.userError s!"reserved library module {m}"
    unless ← (modToFilePath stdlib m "olean").pathExists do
      IO.eprintln s!"missing library module {m}"
      IO.Process.exit 2
    return
  if candidates.isEmpty then
    IO.eprintln s!"missing source for {m}"
    IO.Process.exit 2
  let [source] := candidates | throw <| IO.userError s!"ambiguous {m}: {candidates}"
  let text ← IO.FS.readFile source
  IO.println s!"SOURCE {m} {source}"
  IO.FS.createDirAll (target.parent.getD (out / "src"))
  IO.FS.createDirAll ((modToFilePath (out / "lib") m "olean").parent.getD (out / "lib"))
  IO.FS.writeFile target text
  for dep in ← imports source.toString text do stage out stdlib roots order dep
  order.putStrLn rel

def main (args : List String) : IO Unit := do
  let dir :: lib :: paths := args | throw <| IO.userError "expected output, stdlib and roots"
  let out : FilePath := dir
  let deps ← imports "control" "module\nprelude\npublic import A -- tail\nmeta import B\nimport /- x -/ all C\n"
  unless deps == #[`A, `B, `C] do throw <| IO.userError s!"header parser drift {deps}"
  let visit := stage out lib (paths.map FilePath.mk)
  IO.FS.withFile (out / "order") .write fun h => do
    visit h `CheckBytes
    visit h `CheckFilteredBytes
    visit h `Route
  IO.FS.withFile (out / "native") .write fun h => visit h `NativeMain
