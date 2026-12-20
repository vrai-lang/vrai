import PortableDigest

namespace Portable

-- Ordered SHA-256 manifest of the 278 shared source modules in the
-- family verifier. This inventory comes from the trusted distribution.
def basePin := "7a7aa88a2f9b027d8431ce3e5f71d680e6f802bec094e4dad16c200534d4c2ff"

def checkBase : IO Unit := do
  let inventory ← IO.FS.readFile "base"
  unless inventory.endsWith "\n" do throw (IO.userError "incomplete base inventory")
  let mut manifest := ""
  for name in (inventory.splitOn "\n").dropLast do
    unless (name.splitOn "/").all (fun part =>
        !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_')) do
      throw (IO.userError "invalid base module")
    let file := name ++ ".lean"
    let hash := sha256 (← IO.FS.readBinFile file)
    manifest := manifest ++ hash ++ "  " ++ file ++ "\n"
  unless sha256 manifest.toUTF8 == basePin do throw (IO.userError "stale base sources")

#eval checkBase

end Portable
