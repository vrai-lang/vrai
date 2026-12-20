import PortableDigest

namespace Portable
open Lean

/- The verifier supplies the policy. No report field is read as a file
name, declaration name, import or Lean syntax. -/
structure Policy where
  entry : String
  model : String
  carrier : String
  stem : String
  anchor : Nat
  invariant : String
  spanLo : Nat
  spanHi : Nat
  generated : List String
  deadlock : Bool
  familyRoot : String
  additionalRoots : List Name
  sourceHash : String
  exportHash : String
  templatesHash : String
  aliases : List (String × String)
  checker : String
  checkerHash : String

def Policy.subject (p : Policy) : Json := Json.mkObj [
  ("entry", .str p.entry), ("selection", .str p.model), ("carrier", .str p.carrier),
  ("anchor", toJson p.anchor), ("stem", .str p.stem), ("deadlock", .bool p.deadlock),
  ("generated", toJson p.generated.length), ("assumptions", .arr #[]), ("inductive", .arr #[]),
  ("invariants", toJson [p.invariant.splitOn "::"])]

private def request (p : Policy) : Json :=
  let site := Json.mkObj [("file", .str p.entry), ("lo", toJson p.spanLo), ("hi", toJson p.spanHi)]
  let setting := Json.mkObj [("position", .num 0), ("site", site)]
  let binding := Json.mkObj [("model", .str p.model), ("bindings", Json.mkObj [])]
  let model := Json.mkObj [("entry", .str p.entry), ("binding", binding)]
  let key := Json.mkObj [
    ("model", model), ("kind", .str "invariant"), ("name", .str p.invariant),
    ("occurrence", .num 0), ("origin", Json.mkObj [("setting", setting)]),
    ("specialization", .arr #[])]
  Json.mkObj [("key", key), ("resolution", .str "resolved")]

private def statement (root text : String) : Json := Json.mkObj [
  ("name", .str ("F0029.Induction.Run." ++ root)), ("type", .str text),
  ("sha256", .str (sha256 text.toUTF8))]

def Policy.claim (p : Policy) (source : String) : Json :=
  let graph := Json.arr #[.str p.entry, Json.mkObj [(p.entry, .str source)], .arr #[]]
  let mandatory := ["initialization", "type_checks"] ++ (if p.deadlock then ["deadlock"] else [])
  let family := "∀ n : Nat, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) \"" ++ p.model ++ "\""
  Json.mkObj [
    ("schema", .str "vrai.portable-family/1"), ("exit", .num 0), ("verdict", .str "certified"),
    ("status", .str "safe"), ("policy", .str "proof_only"),
    ("requested", .str "auto"), ("selected", .str "parametric"),
    ("limits", Json.mkObj [("states", .null), ("memory_mib", .num 16384), ("threads", .num 1)]),
    ("mandatory", toJson mandatory), ("requests", .arr #[request p]),
    ("domain", Json.mkObj [("positive_atoms", Json.mkObj [("carrier", .str p.carrier)])]),
    ("subject", p.subject), ("generated", toJson p.generated),
    ("claim", .str "every_positive_n"), ("source", .str p.sourceHash),
    ("graph", .str (sha256 graph.compress.toUTF8)), ("export", .str p.exportHash),
    ("templates", .str p.templatesHash), ("checker", .str p.checkerHash),
    ("toolchain", .str "leanprover/lean4:v4.37.0"), ("reductions", .arr #[]), ("cached", .bool false),
    ("trust", toJson ["stock_lean", "reviewed_verifier", "reviewed_source_graph", "surface_quotation"]),
    ("axioms", toJson ["Classical.choice", "Quot.sound", "propext"]),
    ("statements", .arr #[statement "checkedExport" "ElabSafe (Tr.Frontend.tr raw.1) raw.2",
      statement p.familyRoot family])]

private def readInput (file : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk file .read
  let bytes ← h.read 65537
  unless bytes.size ≤ 65536 && (← h.read 1).isEmpty do
    throw (IO.userError "portable input too large")
  return bytes

-- Reconstruct the M8 map from the actual proof sources before compiling
-- any of them. Only the verifier distribution supplies module names.
private def verifyProofInputs (p : Policy) : IO Unit := do
  let inventory ← IO.FS.readFile "proof"
  let names := (inventory.splitOn "\n").dropLast
  unless inventory.endsWith "\n" && names.contains p.checker && decide names.Nodup do
    throw (IO.userError "invalid proof inventory")
  let mut templates : List (String × Json) := []
  for name in names do
    unless !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_') do
      throw (IO.userError "invalid proof module")
    let hash := sha256 (← IO.FS.readBinFile (name ++ ".lean"))
    if name == p.checker then
      unless hash == p.checkerHash do throw (IO.userError "stale endpoint checker")
    else
      let key := (p.aliases.lookup name).getD name
      if (templates.lookup key).isSome then throw (IO.userError "duplicate proof alias")
      templates := (key, .str hash) :: templates
  unless sha256 (Json.mkObj templates).compress.toUTF8 == p.templatesHash do
    throw (IO.userError "stale proof templates")

/-- Exact canonical encoding rejects duplicates, extra fields and trailing
data. Only the reviewed graph ever reaches the Surface decoder. -/
def reviewedSurface (p : Policy) : IO ByteArray := do
  unless Lean.versionString == "4.37.0" do throw (IO.userError "wrong Lean version")
  let source ← readInput "source.spock"
  unless sha256 source == p.sourceHash do throw (IO.userError "unreviewed source")
  let some text := String.fromUTF8? source | throw (IO.userError "source encoding")
  let claim := (p.claim text).compress
  let claimHash := sha256 claim.toUTF8
  let head := ("{\"claim\":" ++ claim ++ ",\"seal\":\"" ++ claimHash ++ "\",\"surface\":").toUTF8
  let report ← readInput "report.json"
  unless report.size > head.size + 1 && report.extract 0 head.size == head &&
      report.extract (report.size - 1) report.size == "}".toUTF8 do
    throw (IO.userError "wrong portable claim or seal")
  let surface := report.extract head.size (report.size - 1)
  unless sha256 surface == p.exportHash do throw (IO.userError "unreviewed Surface graph")
  return surface

def prepare (p : Policy) : IO Unit := do
  let surface ← reviewedSurface p
  verifyProofInputs p
  IO.FS.writeBinFile "surface.json" surface
  IO.FS.writeFile "selection" p.model
  IO.FS.writeFile "family" p.carrier

end Portable
