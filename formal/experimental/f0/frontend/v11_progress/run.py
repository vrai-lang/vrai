"""Prove the claim about coffee_can, with both eventualities under its fairness, without a list of states or starts.

    python3 -B run.py BUILD OUT LEAN DUMP WRITER [MODEL ...]

BUILD holds the library that ../v11_sym/build.py makes, and OUT must not exist yet. For each model
`v11_sym/prove.py` proves the states and the step properties first. Then Fair.lean is made from the same graph and
CoffeeCan.lean is checked as it stands here. An audit says what `settled`, the claim of ProgressStatementV11, rests on.
The CLI makes the same claim in a job of its own (../cli/check.py).
"""
import runpy
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SYM = HERE.parent / "v11_sym"
prove = runpy.run_path(str(SYM / "prove.py"))
MODELS = ["hundred_beans", "thousand_beans", "three_thousand_beans"]
STATEMENTS = HERE.parent / "statement_v11"
# In the order of their imports. The library of ../v11_sym does not have the two statements.
MINE = {"Progress": HERE, "ProgressRead": HERE, "TemporalStatementV11": STATEMENTS, "ProgressStatementV11": STATEMENTS,
        "ProgressBind": HERE}
NEEDS = ["F0.V11.Progress.Ranked.eventually", "F0.V11.Progress.continues", "F0.V11.Progress.asks", "F0.V11.answers",
         "F0.V11.Fairness.Fair", "F0.V11.Sym.edge_sound", "F0.V11.readC", "F0.V11.readS", "F0.V11.readR", "F0.V11.readT",
         "F0.V11.Progress.safeT", "ProgressStatementV11.claim", "TemporalStatementV11.claim"]


def library(paths: dict[str, Path]) -> None:
    """Compile the modules that every model shares, and that the library of ../v11_sym does not have."""
    lib = paths["mine"] = paths["out"] / "lib"
    lib.mkdir(parents=True)
    for name, place in MINE.items():
        shutil.copy(place / f"{name}.lean", lib)
        prove["Model"].run(Shared(paths, lib), name, [*prove["FLAGS"], "-o", f"{name}.olean", f"{name}.lean"],
                           prove["MEMORY"])


class Shared:
    """What `Model.run` reads of a model, for a directory that is none."""

    def __init__(self, paths: dict[str, Path], place: Path) -> None:
        self.paths, self.dir = paths, place

    def tally(self, name: str, seconds: float, peak: float, kept: bool = True) -> None:
        print(f"built\t{name}\t{seconds:.1f} CPU s\t{peak:.0f} MB", flush=True)


class Can(prove["Model"]):
    """One model of coffee_can, with the source as it stands or with the changes of a control."""

    def __init__(self, model: str, paths: dict[str, Path], changes: list[tuple[str, str, int]] | None = None,
                 parity: bool = True) -> None:
        """A change is a text of the source, what replaces it and how often it is there."""
        rows = prove["v11"]["table"](SYM / "targets.tsv")
        row = next(r for r in rows if r["entry"].endswith("/coffee_can.spock") and r["model"] == model)
        if not parity:  # the states alone: then the step properties are left out of the scope
            row = {**row, "options": "-", "exclusions": f"step_properties@4,{row['exclusions']}"}
        super().__init__(row, paths)
        self.changes, self.parity = changes or [], parity
        for name in MINE:
            shutil.copy(paths["mine"] / f"{name}.olean", self.dir)

    def graph(self, name: str, *adds: str, more: str = "") -> None:
        if not self.changes:
            return super().graph(name, *adds, more=more)
        text = (prove["ROOT"] / self.row["entry"]).read_text()
        for old, new, count in self.changes:
            if text.count(old) != count:
                raise SystemExit(f"{old!r} is there {text.count(old)} times and not {count}")
            text = text.replace(old, new)
        self.source(name.removesuffix(".json"), "\n".join([text, *((SYM / x).read_text() for x in adds), more]))

    def fair(self) -> None:
        """The fairness and the properties of the graph, which the kernel checks against `answers`."""
        at = f'"graph.json" "{self.row["model"]}"'
        more = "" if self.parity else f"""
/-- The step properties, which `Proof` leaves out here. -/
def properties : Judged := judged% {at}
"""
        self.module("Fair", f"""import Proof
import ProgressRead
set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Progress

/-- The fairness of the model and its properties, as the source has them. -/
def fairness : Fairness := fairness% {at}
def eventualities : List JudgedT := properties% {at}
theorem asked_ok : asks graph model = some (fairness, eventualities) := kernel_rfl%
{more}""")

    def own(self, name: str) -> str:
        """Check a file of this directory against what was made for this model."""
        return self.module(name, (HERE / f"{name}.lean").read_text())

    def audit(self, file: str, root: str, needs: list[str]) -> str:
        names = ", ".join(f"`{n}" for n in needs)
        return self.module(f"{file}Audit", f"""import {file}
import SymAudit
{prove["HEADER"]}
#print axioms {root}
#eval auditSym `{root} [{names}] "{root}"
""")


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:6], strict=True)}
    library(paths)
    for name in sys.argv[6:] or MODELS:
        model = Can(name, paths)
        model.prove()
        states = model.cpu
        model.fair()
        model.own("CoffeeCan")
        said = model.audit("CoffeeCan", "settled", NEEDS)
        print(f"proved\t{name}\tstates {states:.1f} CPU s\tprogress {model.cpu - states:.1f} CPU s\t"
              f"peak {model.peak:.0f} MB\n{said.strip()}", flush=True)


if __name__ == "__main__":
    main()
