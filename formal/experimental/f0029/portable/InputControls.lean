import ReviewedInput

-- Test only. The gate gives these controls their own private input directory.
namespace Portable.Controls
open Lean

def reject (label path changed expected : String) : IO Unit := do
  let original ← IO.FS.readBinFile path
  if original == changed.toUTF8 then throw (IO.userError s!"ineffective control {label}")
  try
    IO.FS.writeFile path changed
    try
      prepare policy
    catch e =>
      unless e.toString == expected do throw e
      IO.println s!"rejected {label}"
      return
    throw (IO.userError s!"unexpected acceptance {label}")
  finally
    IO.FS.writeBinFile path original

def encode (claim surface : Json) : String :=
  (Json.mkObj [("claim", claim), ("seal", .str (sha256 claim.compress.toUTF8)),
               ("surface", surface)]).compress

#eval show IO Unit from do
  let report ← IO.FS.readFile "report.json"
  let parsed ← IO.ofExcept (Json.parse report)
  let claim ← IO.ofExcept (parsed.getObjVal? "claim")
  let surface ← IO.ofExcept (parsed.getObjVal? "surface")
  unless encode claim surface == report do throw (IO.userError "bad control encoder")
  reject "imports-only proof" "FamilyElabSafe.lean" "import Lean\n" "stale proof templates"
  reject "imports-only endpoint" (policy.checker ++ ".lean") "import Lean\n" "stale endpoint checker"
  reject "source newline" "source.spock" ((← IO.FS.readFile "source.spock") ++ "\n") "unreviewed source"
  reject "trailing report byte" "report.json" (report ++ "\n") "wrong portable claim or seal"
  reject "duplicate key" "report.json" (report.replace "{\"claim\":{" "{\"claim\":null,\"claim\":{")
    "wrong portable claim or seal"
  reject "oversized report" "report.json" (String.ofList (List.replicate 65537 'a'))
    "portable input too large"
  reject "wrong graph" "report.json" (encode claim .null) "unreviewed Surface graph"
  let subject ← IO.ofExcept (claim.getObjVal? "subject")
  let weakened := "True"
  let forged := Json.mkObj [("name", .str ("F0029.Induction.Run." ++ policy.familyRoot)),
    ("type", .str weakened), ("sha256", .str (sha256 weakened.toUTF8))]
  let statements ← IO.ofExcept ((← IO.ofExcept (claim.getObjVal? "statements")).getArr?)
  let stale := Json.str (sha256 ByteArray.empty)
  let mutations : List (String × Json) := [
    ("verdict", .str "violation"), ("requests", .arr #[]), ("cached", .bool true),
    ("mandatory", toJson (["initialization", "type_checks"] ++
      if policy.deadlock then [] else ["deadlock"])),
    ("generated", toJson (if policy.generated.isEmpty then ["fake"] else [])),
    ("statements", .arr #[statements[0]!, forged]), ("axioms", toJson ["sorryAx"]),
    ("trust", .arr #[]), ("limits", .null), ("selected", .str "finite"),
    ("reductions", toJson ["symmetry"]), ("claim", .str "instance"),
    ("source", stale), ("graph", stale), ("templates", stale), ("checker", stale),
    ("toolchain", .str "other"), ("imports", toJson ["Untrusted"]),
    ("export", .str (sha256 "null".toUTF8))]
  for (field, value) in mutations do
    let changed := claim.setObjVal! field value
    let resealed := encode changed (if field == "export" then .null else surface)
    reject ("resealed " ++ field) "report.json" resealed "wrong portable claim or seal"
  let settings : List (String × Json) := [("selection", .str "other"), ("carrier", .str "Other"),
    ("anchor", toJson (policy.anchor + 1)), ("deadlock", .bool (!policy.deadlock)), ("stem", .str "other"),
    ("invariants", .arr #[]), ("generated", toJson (if policy.generated.isEmpty then 1 else 0))]
  for (key, value) in settings do
    let changed := claim.setObjVal! "subject" (subject.setObjVal! key value)
    reject ("resealed subject " ++ key) "report.json" (encode changed surface) "wrong portable claim or seal"
  prepare policy

end Portable.Controls
