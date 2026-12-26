"""Retain the original source statement in an experimental symmetry claim."""
from pathlib import Path

from experimental import HEADER, Tools


def statement(tools: Tools, case: Path, result: str, induction: bool) -> str:
    if not result.startswith("startup and eager joined"):
        return result
    if induction:
        [proof] = case.glob("*/proof/*/Entry.olean")
        case = proof.parent
        prior = """by
  first
    | exact Rename.Statement.states _root_.result
    | exact Rename.Statement.steps _root_.result
    | exact Rename.Statement.refinement _root_.result"""
    else:
        prior = "Rename.Statement.finite (coverage := program.scope) kernel_rfl% safety"

    setting = "factors" if induction else "names"
    (case / "Covered.lean").write_text(f"""import Entry
import RenameStatement
{HEADER}
def prior : Rename.Statement.Prior graph model := {prior}
def residual := Rename.Statement.remaining prior.scope

theorem covered : Rename.Statement.Claim graph model prior.scope prior.basis {setting} residual :=
  Rename.Statement.cover prior entry kernel_rfl%

#eval IO.println ("remaining [" ++ String.intercalate ", "
  (residual.map fun x => x.1 ++ "@" ++ toString x.2) ++ "]")
""")
    remaining = tools.run(case, "Covered")
    if not remaining.startswith("remaining [") or not remaining.endswith("]"):
        raise RuntimeError(remaining[:500])
    if induction:
        (case / "CoveredAudit.lean").write_text("""import Covered
import SymAudit
#eval auditSym `covered [``result, ``F0.V11.Rename.Statement.cover, ``F0.V11.Rename.Eager.startup,
  ``F0.V11.Rename.Eager.laws, ``F0.V11.Rename.symmetric, ``F0.V11.readC] "covered"
""")
        log = " ".join(tools.run(case, "CoveredAudit").split())
        if "SYMBOLIC covered: closures 0" not in log or "legacy 0/0, search 0/0" not in log:
            raise RuntimeError(log[:300])
    else:
        tools.audit(case, "Covered", "covered", "Rename.Statement.cover", "Rename.Eager.startup",
                    "Rename.Eager.ofTree", "Rename.symmetric", "closedR")
    return f"draft {result}, {remaining}"
