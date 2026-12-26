"""Join eager state evaluation to checks of constants, assumptions and init."""
from pathlib import Path

from experimental import HEADER, Tools


def startup(tools: Tools, case: Path, result: str, induction: bool) -> str:
    if not result.startswith("eager joined"):
        return result
    if induction:
        [proof] = case.glob("*/proof/*/Eager.olean")
        case = proof.parent
    (case / "CheckEntry.lean").write_text("""import Eager
import RenameEntry
open F0.V11
def main (_ : List String) : IO Unit := IO.println (Rename.Eager.startCheck graph model)
""")
    answer = tools.run(case, "CheckEntry", "check")
    preamble = f"""import Eager
import RenameEntry
{HEADER}
"""
    if answer == "false":
        (case / "RefusedEntry.lean").write_text(preamble + """
theorem declined : Rename.Eager.startCheck graph model = false := kernel_rfl%
""")
        tools.run(case, "RefusedEntry")
        return "refused eager startup"
    if answer != "true":
        raise RuntimeError(answer[:500])

    setting = "factors" if induction else "names"
    state_proof = "eager" if induction else "eager.2"
    (case / "Entry.lean").write_text(preamble + f"""
theorem entry : Rename.Eager.Checked graph model {setting} ∧ Rename.Eager.Startup graph model :=
  ⟨{state_proof}, Rename.Eager.startup kernel_rfl%⟩
""")
    tools.run(case, "Entry")
    if induction:
        (case / "EntryAudit.lean").write_text("""import Entry
import SymAudit
#eval auditSym `entry [``result, ``F0.V11.Rename.Eager.startup,
  ``F0.V11.Rename.Eager.laws, ``F0.V11.Rename.symmetric, ``F0.V11.readC] "entry"
""")
        log = " ".join(tools.run(case, "EntryAudit").split())
        if "SYMBOLIC entry: closures 0" not in log or "legacy 0/0, search 0/0" not in log:
            raise RuntimeError(log[:300])
    else:
        tools.audit(case, "Entry", "entry", "Rename.Eager.startup", "Rename.Eager.ofTree", "closedR")
    return f"startup and {result}"
