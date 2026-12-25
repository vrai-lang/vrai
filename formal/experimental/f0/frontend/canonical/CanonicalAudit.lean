import CanonicalRules
import CanonicalControls
import CanonicalPCR
import CanonicalNames
import CanonicalCompatibility
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace CanonicalAudit
open Lean F0029.B0.V1.Inventory
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def audit (root : Name) : Inspect Unit := do
  let env ← getEnv
  let axs ← collectAxioms root
  unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError "unexpected axiom {root} {axs}"
  let nodes ← constants env root
  let edges ← imports env root
  let mut rows := #[]
  for n in nodes.toList do
    let m ← owner env n
    if legacy n || legacy m then throwError "legacy dependency {n}"
    rows := rows.push (n.toString,m.toString)
  if edges.any (fun (m,_) => legacy m) then throwError "legacy import"
  for n in [``SourceSem.search, ``SourceSem.explore, ``SourceSem.reach, ``SourceSem.findTrace] do
    if nodes.contains n then throwError "search dependency {n}"
  for (m,_) in edges do
    if [`BoundSearch,`FiniteSearch,`ExpandedSearch].contains m then throwError "search import {m}"
  if root == ``F0.Canonical.read || root == ``F0.Canonical.PCR.verified then
    for forbidden in [``SourceSem.load, ``SourceSem.readFrame, ``SemSystemV2.lower,
        ``F0.Loading.read, ``SourceSem.explore, ``SourceSem.search] do
      if nodes.contains forbidden then throwError "second reader or search dependency {forbidden}"
    for expected in [``F0.Loading.frame, ``F0.Loading.bounds, ``SemSystemV2.dispatch,
        ``F0.Loading.checkedStarts] do
      unless nodes.contains expected do throwError "missing canonical dependency {expected}"
  IO.FS.writeFile (root.toString ++ ".constants") (toJson rows).compress
  IO.FS.writeFile (root.toString ++ ".imports") (toJson (edges.map fun (m,is) =>
    (m.toString,is.map Name.toString))).compress
  logInfo m!"CLEAN {root} {nodes.size} {edges.size} {axs}"

end CanonicalAudit
