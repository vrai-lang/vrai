"""Check selected maps and spec actions on the entire finite source proof."""
from pathlib import Path

from experimental import HEADER, Tools, partitions


CLAIM = """Rename.Eager.Mapped graph model prior.scope
    (Rename.Statement.properties graph model) (Rename.Statement.selected graph model) names residual"""


def check_requests(tools: Tools, case: Path, result: str) -> str:
    if not result.startswith("draft startup and eager joined safe\t"):
        return result
    (case / "CheckMaps.lean").write_text("""import States
import RenameRequests
open F0.V11
def main (_ : List String) : IO Unit := do
  let eager := Rename.Eager.requestsOf context
  if !opensAll eager then IO.println "start"
  else if !(t.every (goodR eager t)) then IO.println "step"
  else IO.println "ready"
""")
    outcome = tools.run(case, "CheckMaps", "check")
    if outcome == "start":
        (case / "Refusal.lean").write_text(f"""import Covered
import RenameRequests
{HEADER}
theorem declined : ¬ {CLAIM} := Rename.Eager.failedStart same kernel_rfl%
""")
        tools.run(case, "Refusal")
        tools.audit(case, "Refusal", "declined", "Rename.Eager.failedStart", "readR")
        return "refused eager initial refinement"
    if outcome == "step":
        return "refused eager refinement on closure"
    if outcome != "ready":
        raise RuntimeError(outcome[:400])

    count = int(result.split("\t")[1].split(",")[0])
    leaves, inner = partitions(count)
    combined = "import Covered\n"
    for p in leaves:
        (case / f"Map{p}.lean").write_text(f"""import States
import RenameRequests
{HEADER}
theorem r{p} : Refines (Rename.Eager.requestsOf context) t t{p} :=
  (kernel_rfl% : t{p}.every (goodR (Rename.Eager.requestsOf context) t) = true)
""")
        tools.run(case, f"Map{p}")
        combined += f"import Map{p}\n"
    combined += HEADER
    for p in inner:
        combined += f"""theorem r{p} : Refines (Rename.Eager.requestsOf context) t t{p} :=
  Refines.node r{p}0 (kernel_rfl% : goodR (Rename.Eager.requestsOf context) t v{p} = true) r{p}1
"""
    (case / "Mapped.lean").write_text(combined + f"""
theorem checkedMaps : {CLAIM} :=
  Rename.Eager.mapped covered same kernel_rfl% c kernel_rfl% r
""")
    tools.run(case, "Mapped")
    tools.audit(case, "Mapped", "checkedMaps", "Rename.Eager.mapped", "Rename.Statement.cover",
                "Rename.Eager.startup", "holds_tree", "readR", "closedR")
    return f"eager requests and {result}"
