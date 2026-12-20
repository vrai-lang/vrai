import InputControls

namespace Portable.Controls
open Lean

-- Both directions for each pair, including the otherwise very similar
-- publish and bounded_publish. Check that the control is genuinely sealed.
#eval show IO Unit from do
  let original ← IO.ofExcept (Json.parse (← IO.FS.readFile "report.json"))
  let claim ← IO.ofExcept (original.getObjVal? "claim")
  for name in ["publish", "tcommit", "bounded_publish"] do
    let entry := name ++ ".spock"
    if entry == policy.entry then continue
    let source ← IO.FS.readFile entry
    let report ← IO.FS.readFile (name ++ ".json")
    let other ← IO.ofExcept (Json.parse report)
    let foreignClaim ← IO.ofExcept (other.getObjVal? "claim")
    let surface ← IO.ofExcept (other.getObjVal? "surface")
    let graph := Json.arr #[.str entry, Json.mkObj [(entry, .str source)], .arr #[]]
    let hashes := [("source", sha256 source.toUTF8), ("graph", sha256 graph.compress.toUTF8),
                   ("export", sha256 surface.compress.toUTF8)]
    unless encode foreignClaim surface == report do throw (IO.userError "invalid control seal")
    let mut changed := claim
    for (key, hash) in hashes do
      unless (← IO.ofExcept (foreignClaim.getObjVal? key)) == Json.str hash do
        throw (IO.userError s!"invalid {name} control {key}")
      changed := changed.setObjVal! key (.str hash)
    reject (name ++ " report") "report.json" report "wrong portable claim or seal"
    reject (name ++ " source") "source.spock" source "unreviewed source"
    reject (name ++ " export") "report.json" (encode claim surface) "unreviewed Surface graph"
    reject ("resealed " ++ name ++ " binding") "report.json" (encode changed surface)
      "wrong portable claim or seal"
    let literal ← IO.FS.readBinFile "source.spock"
    try
      IO.FS.writeFile "source.spock" source
      reject ("resealed " ++ name ++ " pair") "report.json" (encode changed surface) "unreviewed source"
    finally
      IO.FS.writeBinFile "source.spock" literal
  prepare policy

end Portable.Controls
