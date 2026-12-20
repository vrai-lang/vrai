import PublishInput

-- Test only. The gate gives these controls their own private input directory.
namespace Portable.Controls
open Lean

private def reject (label path changed expected : String) : IO Unit := do
  let original ← IO.FS.readBinFile path
  if original == changed.toUTF8 then throw (IO.userError s!"ineffective control {label}")
  try
    IO.FS.writeFile path changed
    try
      prepare publish
    catch e =>
      unless e.toString == expected do throw e
      IO.println s!"rejected {label}"
      return
    throw (IO.userError s!"unexpected acceptance {label}")
  finally
    IO.FS.writeBinFile path original

private def encode (claim surface : Json) : String :=
  (Json.mkObj [("claim", claim), ("seal", .str (sha256 claim.compress.toUTF8)),
               ("surface", surface)]).compress

#eval show IO Unit from do
  let report ← IO.FS.readFile "report.json"
  let parsed ← IO.ofExcept (Json.parse report)
  let claim ← IO.ofExcept (parsed.getObjVal? "claim")
  let surface ← IO.ofExcept (parsed.getObjVal? "surface")
  unless encode claim surface == report do throw (IO.userError "bad control encoder")
  reject "imports-only proof" "FamilyPublishSafe.lean" "import Lean\n" "stale proof templates"
  reject "imports-only endpoint" "ProductionEndpoints.lean" "import Lean\n" "stale endpoint checker"
  reject "source newline" "source.spock" ((← IO.FS.readFile "source.spock") ++ "\n") "unreviewed source"
  reject "trailing report byte" "report.json" (report ++ "\n") "wrong portable claim or seal"
  reject "wrong graph" "report.json" (encode claim .null) "unreviewed Surface graph"
  let subject ← IO.ofExcept (claim.getObjVal? "subject")
  let mutations : List (String × Json) := [
    ("verdict", .str "violation"), ("requests", .arr #[]), ("cached", .bool true),
    ("subject", subject.setObjVal! "selection" (.str "other")),
    ("export", .str (sha256 "null".toUTF8))]
  for (field, value) in mutations do
    let changed := claim.setObjVal! field value
    let resealed := encode changed (if field == "export" then .null else surface)
    reject ("resealed " ++ field) "report.json" resealed "wrong portable claim or seal"
  prepare publish

end Portable.Controls
