"""One isolated proof of the unsigned constrained statement. No discovery."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ranked import certify, check, declarations, replay

EXPAND = """import Report
#eval show IO Unit from do
  let some (g, _) ← Report.expanded | throw (IO.userError "no declared inductive predicates")
  IO.FS.writeFile "graph.json" (Surface.encGraph g).compress
"""
SETTLE = """import Verify
import SpecRankAudit
open F0.V11
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def original : Surface.Graph := inputGraph% "original.json"
def inventory : SpecRankStatementV11.Inventory := specInventory%
theorem settled : SpecRankStatementV11.Claim original Job.model inventory :=
  SpecRankStatementV11.claim kernel_rfl% kernel_rfl% Job.result
"""
AUDIT = """import Settled
example : original = (inputGraph% "original.json") := rfl
example : Job.model = modelName% := kernel_rfl%
#eval auditSym `settled SpecRankAudit.needs "settled"
#eval IO.FS.writeFile "inventory.json" (Lean.toJson inventory).compress
"""


def run(lib: Path, job: Path) -> None:
    lean = check.compiler()
    (job / "Expand.lean").write_text(EXPAND)
    cost = check.compile_module(lean, lib, job, "Expand")
    model = (job / "model").read_text()
    graph = (job / "graph.json").read_bytes()
    seconds, budget = certify(job, job, graph, model, declarations(graph, model), spec=True)
    replay(lib, job, cost + seconds, budget, spec=True, settled=(SETTLE, AUDIT))


if __name__ == "__main__":
    try:
        run(Path(sys.argv[1]), Path.cwd())
    except check.STOPPED as error:
        print(str(error)[:500])
        sys.exit(1)
