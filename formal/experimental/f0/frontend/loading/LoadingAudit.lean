import LoadingControls
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

run_cmd do
  let env ← getEnv
  for root in [``F0.Loading.read, ``F0.Loading.prepare,
      ``F0.Loading.Controls.linked, ``F0.Loading.Controls.ranges,
      ``F0.Loading.Controls.records, ``F0.Loading.Controls.entries,
      ``F0.Loading.Controls.barriers, ``F0.Loading.Controls.channel] do
    let axs ← collectAxioms root
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError "unexpected axiom {axs}"
    let nodes ← constants env root
    let edges ← imports env root
    let mut rows := #[]
    for n in nodes.toList do
      let m ← owner env n
      if legacy n || legacy m then throwError "legacy dependency {n}"
      rows := rows.push (n.toString,m.toString)
    if edges.any (fun (m,_) => legacy m) then throwError "legacy import"
    IO.FS.writeFile (root.toString ++ ".constants") (toJson rows).compress
    IO.FS.writeFile (root.toString ++ ".imports") (toJson (edges.map fun (m,is) =>
      (m.toString,is.map Name.toString))).compress
    logInfo m!"{root}: {axs}, {nodes.size} constants, {edges.size} imports, zero legacy"
