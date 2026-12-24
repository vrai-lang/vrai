"""Load models without evaluating their starts, for those whose starts do not fit in memory.

    python3 -B prove.py BUILD OUT LEAN DUMP

BUILD holds a library made by build.py. OUT must not exist yet. The targets are the `resource` rows of `v11/` that
no other lane has proved. The theorem of a row is made from the columns of that row, and the kernel decides. A row
is written only if its proof and its audit both compile within the memory cap of `v11_sym`.
"""
import csv
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
rows = runpy.run_path(str(HERE / "rows.py"))
sym = runpy.run_path(str(FRONTEND / "v11_sym/prove.py"))
v11 = sym["v11"]
Row = dict[str, str]
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11 F0.V11.Sym F0.V11.Loads SourceStatementV11 StartFreeV11
"""


class Load(sym["Model"]):
    """One model in a directory of its own. The runner is that of the symbolic lane."""

    def __init__(self, row: Row, paths: dict[str, Path]) -> None:
        super().__init__(dict(row, states="-", options="-", adds="-"), paths)
        pin = rows["pins"]()[row["entry"]]
        self.record = {c: row[c] for c in ("entry", "model", "scope", "exclusions", "constraints")} | {
            c: pin[c] for c in ("source_sha256", "graph_sha256")}

    def statement(self) -> str:
        slots = [] if self.row["constraints"] == "-" else self.row["constraints"].split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        return (f"StartsNotEvaluated graph model ({v11['settings'](self.row['exclusions'])}) [{named}] "
                "(pendingOf graph model)")

    def prove(self) -> Row:
        at = f'"graph.json" "{self.row["model"]}"'
        self.graph("graph.json")
        self.module("Proof", f"""import StartFree
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{self.row["model"]}"
/-- No start is listed here. -/
def context : Context := contextStub% {at}
def scope : F0.Canonical.Coverage := {v11["coverage"](self.scope())}
theorem around : AroundC graph model context (initPlace% {at}) :=
  aroundC (asked% {at}) kernel_rfl% fun _ => kernel_rfl%

/-- The source loads up to its run of `init`, which was not evaluated. Nothing is claimed about any state. -/
theorem result : {self.statement()} :=
  startsNotEvaluated (coverage := scope) kernel_rfl% rfl kernel_rfl% around
""")
        self.module("ProofAudit", f"""import Proof
import StartFreeAudit
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : {self.statement()} := _root_.result
#eval auditStartFree `result "result"
""")
        return self.record | dict(outcome=rows["OUTCOME"], starts="-", audit_roots="1", cpu_s=f"{self.cpu:.1f}",
                                  peak_mb=f"{self.peak:.0f}")


def targets() -> list[Row]:
    """The rows that `v11` could not load, without those that another lane has proved."""
    proved = {(r["entry"], r["model"]) for lane in ("v11_cert/v11_cert_coverage.tsv", "v11_sym/results.tsv")
              for r in rows["table"](FRONTEND / lane) if r["outcome"] in ("safe", "violation")}
    return [r for r in rows["table"](FRONTEND / "v11/v11_coverage.tsv")
            if r["outcome"] == "resource" and (r["entry"], r["model"]) not in proved]


def main() -> None:
    paths = {k: Path(x).resolve() for k, x in zip(("build", "out", "lean", "dump"), sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    failed = False
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, rows["FIELDS"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in targets():
            name = sym["named"](row)
            try:
                record = Load(row, paths).prove()
            except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
                failed = True
                print("FAILED", name, e, flush=True)
                continue
            writer.writerow(record)
            f.flush()
            print(record["outcome"], name, f"{record['cpu_s']} CPU s, {record['peak_mb']} MB", flush=True)
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
