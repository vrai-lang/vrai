"""Write the #581 audit module: every theorem's exact statement and axioms.

Usage: python3 -B audit.py > OUT/SemAudit.lean

The theorem list is read from the modules themselves, so a new theorem is audited without
editing this file. The definitions the statements are written in are printed too.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = [
    "SemVerdict", "SemVerdictControls", "SemEngine", "SemEngineControls", "SemOutcome",
    "SemOutcomeLostUpdate", "SemCorrupt", "SemCorruptControls", "SemEffectControls", "SemAdmission",
]
DEFINITIONS = [
    "SourceSem.Diagnosis", "SourceSem.Closure", "SourceSem.Checks", "SourceSem.closedSafe",
    "SourceSem.checkSafe", "SourceSem.Path", "SourceSem.Replay", "SourceSem.pathB",
    "SourceSem.checkReplay", "SourceSem.Failure.slot?", "SourceSem.namesSlot",
    "SourceSem.firstFailing", "SourceSem.pick", "SourceSem.enginePick",
    "SourceSem.engineDiagnose", "SourceSem.ordersAgree", "SourceSem.engineNames",
    "SourceSem.EngineNames", "SourceSem.checkReported", "SourceSem.agreeAt",
    "SourceSem.Outcome.Corrupt.mutants", "SourceSem.Outcome.Corrupt.acceptsWith",
    "SourceSem.Outcome.Corrupt.refusals",
    "SourceSem.Safe", "SourceSem.Violation", "SourceSem.IsTrace",
    "SourceSem.Domain.FiniteClaim", "SourceSem.Outcome.FiniteViolation",
    "SourceSem.Outcome.toPhysical", "SourceSem.Outcome.ofPhysical",
    "SourceSem.Outcome.evidence", "SourceSem.Outcome.Agrees", "SourceSem.Outcome.agrees",
    "SourceSem.Outcome.boundSlot",
]


def theorems(module: str) -> list[str]:
    text = (HERE / f"{module}.lean").read_text()
    space = re.search(r"^namespace (\S+)", text, re.M).group(1)
    return [f"{space}.{name}" for name in re.findall(r"^theorem (\S+)", text, re.M)]


def main() -> None:
    lines = [
        "import SemOutcomeLostUpdate", "import SemEngineControls", "import SemCorruptControls",
        "import SemEffectControls", "import SemAdmission", "",
        "set_option pp.proofs false", "",
    ]
    lines += [f"#print {d}" for d in DEFINITIONS]
    for module in MODULES:
        for name in theorems(module):
            lines += [f"#check @{name}", f"#print axioms {name}"]
    print("\n".join(lines))


if __name__ == "__main__":
    main()
