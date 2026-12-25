"""Prove that a ranking of a model proves its property, without listing a state.

    python3 -B rank.py BUILD OUT LEAN DUMP WRITER RANKER [FILE::MODEL ...]

BUILD holds a library made by build.py. WRITER is symhint and RANKER is rankhint, both made by native.py. OUT must
not exist yet. The two writers propose certificates, and the kernel decides. Every result is a
`RankingStatementV11.Claim`: the model is safe, and one entry of its `rankings` proves the property that it names. A row
counts only if its proof and both audits compile. Without names, every row of targets.tsv runs, one after the other.
A name may also be in open.tsv, as in `v11_sym`: a row that has no proof, or one of more than 30 CPU minutes.

`exclusions` is what the semantics of the states leaves out, as in `v11_sym`, and `open` what the claim leaves out. JOBS
and SAMPLE are those of `v11_sym/prove.py`.
"""
import csv
import json
import runpy
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sym = runpy.run_path(str(HERE.parent / "v11_sym/prove.py"))
v11 = sym["v11"]
FIELDS = ("entry model ranking property outcome scope open constraints cells facts predicates parts rank_parts "
          "hint_s rank_hint_s rank_kernel_s cpu_s peak_mb cert_kb rank_kb audit_roots detail").split()
NAMES = ("build", "out", "lean", "dump", "writer", "ranker")


class Ranking(sym["Model"]):
    """One row in a directory of its own. The safety half is that of `v11_sym`, with another statement at its end."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path]) -> None:
        super().__init__(row, paths)
        self.rank: dict = {}
        self.record.update(ranking=row["ranking"], open=row["open"], scope="full" if row["open"] == "-" else "projected")

    @property
    def maps(self) -> str:
        """`prove` asks `mapped` for the end of the proof if this is set. There are no requests here."""
        return "ranking"

    def ranker(self, *options: str, cert: str = "cert.json", out: str = "rank.json") -> None:
        """Write the certificate of the ranking. This process is as untrusted as the other writer."""
        source, model = "graph.json", self.row["model"]
        if self.row["hint"] != "-":
            source, model = "hint.json", self.row["hint"].split("::")[1]
        chosen = [] if self.row["options"] == "-" else self.row["options"].split()
        paths = self.paths
        self.paths = {**paths, "writer": paths["ranker"]}
        try:
            self.run("rankhint", ["graph.json", self.row["model"], source, model, cert, self.row["ranking"], out,
                                  *chosen, *options], None)
        finally:
            self.paths = paths

    def hint(self) -> None:
        super().hint()
        before = self.cpu
        self.ranker()
        self.rank = json.loads((self.dir / "rank.json").read_text())
        self.record.update(property=self.rank["property"], rank_hint_s=f"{self.cpu - before:.1f}",
                           rank_kb=(self.dir / "rank.json").stat().st_size // 1000)

    def statement(self, left: str = "[]") -> str:
        slots = [] if self.row["constraints"] == "-" else self.row["constraints"].split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        return (f"RankingStatementV11.Claim graph model ({v11['settings'](self.row['open'])}) [{named}] settings "
                "ranked.source (pendingOf graph model)")

    def needs(self) -> str:
        return "[``RankingStatementV11.claim]"

    def data(self) -> None:
        at = f'"graph.json" "{self.row["model"]}"'
        self.module("Data", f"""import SymRead
import RankSym
import RankingStatementV11
import CanonicalQuote
{sym["HEADER"]}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{self.row["model"]}"

/-- No start is listed here, and no state is anywhere else. -/
def context : Context := contextStub% {at}
def scope : F0.Canonical.Coverage := {v11["coverage"](self.row["exclusions"])}
def place : Nat := initPlace% {at}
def asked : List Filter := asked% {at}

/-- What the source says of its rankings, and the one that is proved, linked. -/
def read : Rankings × Ranked := ranked% {at} {self.row["ranking"]}
def settings : Rankings := read.1
def ranked : Ranked := read.2

/-- The skeleton of the states and the predicates that they satisfy, with the table of the ranking. -/
def hint : Hint := {{ (sym% "cert.json" "hint" : Hint) with steps := ranked.table }}
def startFrames : List Frame := sym% "cert.json" "startFrames"
def start : Cert Landing := sym% "cert.json" "start"
def startSubs : Subs Landing := sym% "cert.json" "startSubs"
def pick : List Pick := sym% "cert.json" "pick"
def step : StepCert := sym% "cert.json" "step"

def quots : List (Int × Atom) := sym% "rank.json" "quots"
def rank : RankCert := sym% "rank.json" "rank"
/-- The same invariant, with the quotients that the ranking asks for. -/
def rankHint : Hint := {{ hint with quots }}
""")

    def mapped(self, cert: dict) -> str:
        """Prove what the ranking owes. Returns the rest of the module with the result."""
        before, parts = self.cpu, int(self.record["parts"])
        runs = {n: self.pieces(f"{n}x", f"{n}Run", "context rankHint ranked rank", self.rank[f"{n}Parts"])
                for n in ("rest", "near", "help")}
        self.record.update(rank_kernel_s=f"{self.cpu - before:.1f}", rank_parts=int(self.record["parts"]) - parts)
        return f"""
/-- Each state is in order by itself, each step of `next` stays or reaches the goal and raises no rank, each step of the
helper is admitted and lowers it, and `next` has every step of the helper. -/
theorem ranks : RankCheck context rankHint ranked rank where
  rest := all_of {runs["rest"]} kernel_rfl%
  near := all_of {runs["near"]} kernel_rfl%
  help := all_of {runs["help"]} kernel_rfl%
  part := kernel_rfl%

theorem from_source : rankedOf graph model {self.row["ranking"]} = .ok (settings, ranked) := kernel_rfl%

/-- No reachable state fails, and the ranking proves its property, within the stated scope and constraints. -/
theorem result : {self.statement()} :=
  RankingStatementV11.claim (coverage := scope) kernel_rfl%
    (Sym.live hint quots around same_scope starts steps from_source rfl ranks)
"""

    def prove(self) -> None:
        super().prove()
        if self.record["outcome"] != "safe":
            return
        self.module("RankProofAudit", f"""import Proof
import RankAudit
{sym["HEADER"]}
#eval auditRank `result [``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] "result"
""")
        self.record.update(outcome="ranked", audit_roots=2, detail="-")

    def lost(self) -> str | None:
        """What the ranking's writer could not close first, if it got that far. It refutes no model: the invariant may
        be too weak."""
        path = self.dir / "rank.json.failure"
        if not path.exists():
            return None
        found = json.loads(path.read_text())
        return f"{found['phase']}: {found['obligation']}"

    def attempt(self) -> dict[str, object]:
        """A row is `ranked` with a proof and `open` without one."""
        try:
            self.prove()
        except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
            found = self.diagnosis()
            why = self.lost() or (sym["said"](found) if found else " ".join(str(e).split())[-400:])
            self.record.update(outcome="open", detail=why)
        self.record.update(cpu_s=f"{self.cpu:.1f}", peak_mb=f"{self.peak:.0f}")
        return {k: self.record.get(k, "-") for k in FIELDS}


def main() -> None:
    paths = {k: Path(x).resolve() for k, x in zip(NAMES, sys.argv[1:7], strict=True)}
    wanted = set(sys.argv[7:])
    rows = v11["table"](HERE / "targets.tsv")
    if wanted:
        rows = [r for r in rows + v11["table"](HERE / "open.tsv") if sym["named"](r) in wanted]
        if {sym["named"](r) for r in rows} != wanted:
            raise SystemExit("not in targets.tsv or open.tsv")
    paths["out"].mkdir(parents=True)
    start, failed = time.monotonic(), False
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in rows:
            record = Ranking(row, paths).attempt()
            writer.writerow(record)
            f.flush()
            failed |= record["outcome"] != "ranked"
            print(*(f"{k}={record[k]}" for k in FIELDS[2:]), sym["named"](row), flush=True)
    print(f"wall {time.monotonic() - start:.0f}s")
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
