import PublishControls

namespace Portable.Controls
open Lean

-- Same model, carrier, invariant, deadlock and anchor as publish. Use
-- the genuine bounded export, including its generated predicate.
#eval show IO Unit from do
  let original ← IO.ofExcept (Json.parse (← IO.FS.readFile "report.json"))
  let claim ← IO.ofExcept (original.getObjVal? "claim")
  let packet ← IO.ofExcept (Json.parse (← IO.FS.readFile "bounded.json"))
  let q ← IO.ofExcept (packet.getObjVal? "request")
  let surface ← IO.ofExcept (q.getObjVal? "surface")
  let source ← IO.FS.readFile "bounded_publish.spock"
  let exportHash := sha256 surface.compress.toUTF8
  let sourceHash := sha256 source.toUTF8
  unless exportHash == "fde4f055b4136032679dd4c2cb481c3e30755098b1e58753d53bc0dbcf9d464b" &&
      sourceHash == "111c1937b8db87d75d499bd4c5562fc16a38370560569ebc10b73b7f54117935" do
    throw (IO.userError "expected reviewed bounded_publish control inputs")
  reject "bounded_publish source" "source.spock" source "unreviewed source"
  reject "bounded_publish export" "report.json" (encode claim surface) "unreviewed Surface graph"
  let substituted := claim.setObjVal! "export" (.str exportHash)
  reject "resealed bounded_publish export" "report.json" (encode substituted surface)
    "wrong portable claim or seal"
  let entry := "bounded_publish.spock"
  let graph := Json.arr #[.str entry, Json.mkObj [(entry, .str source)], .arr #[]]
  let changed := (substituted.setObjVal! "source" (.str sourceHash)).setObjVal! "graph"
    (.str (sha256 graph.compress.toUTF8))
  let literal ← IO.FS.readBinFile "source.spock"
  try
    IO.FS.writeFile "source.spock" source
    reject "resealed bounded_publish pair" "report.json" (encode changed surface) "unreviewed source"
  finally
    IO.FS.writeBinFile "source.spock" literal
  prepare publish

end Portable.Controls
