"""Experimental constrained fair refinement. No driver or ledger output."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_fair_rank"))
import run  # noqa: E402

SUBJECT = """
def graph : Surface.Graph := inputGraph% "graph.json"
def model := {model}
def c : FairContext := within% "graph.json" {model}
def t : Tree := tree% "cert.json"
noncomputable def evidence : Evidence := evidence% "evidence.json"
noncomputable def test := WithinRank.accepts c evidence t
theorem bound : WithinRank.read graph model = some c := kernel_rfl%
theorem starts : startsC c.base.steps.context t = true := kernel_rfl%
theorem opens : opensAll c.whole = true := kernel_rfl%
theorem closed : closesQ (WithinRank.confined c) t evidence.ways = true := kernel_rfl%
"""
RESULT = """
theorem result : WithinRank.Claim graph model (c.all.map (·.at_)) :=
  WithinRank.sound bound kernel_rfl% starts opens closed part
"""
AUDIT = """
example : graph = (inputGraph% "graph.json") := rfl
example : c.judged.isEmpty = false := kernel_rfl%
example : c.base.steps.context.constraints.isEmpty = false := kernel_rfl%
#eval auditFast `Job.result [``F0.V11.WithinRank.read, ``F0.V11.holds_tree, ``F0.V11.closedC,
  ``F0.V11.Empty.fine_sound, ``F0.V11.closesQ_sound] "result"
"""


def prove(lib: Path, job: Path, dump: Path, entry: str, model: str) -> None:
    lean = run.check.compiler()
    job.mkdir(parents=True)
    for source in [run.HERE / "FairRank.lean", run.HERE / "FairRankQuote.lean", HERE / "WithinRank.lean",
                   HERE / "WithinRankCert.lean", HERE / "WithinRankQuote.lean"]:
        run.compile_one(lean, lib, job, source.stem, source.read_text())
    with (job / "graph.json").open("wb") as graph:
        subprocess.run([dump, entry], cwd=run.ROOT, check=True, stdout=graph)
    run.propose(lean, lib, job, HERE / "ProposeWithin.lean", model)
    data = ("import WithinRankQuote\nimport CanonicalQuote\nimport SourceStatementV11\n" +
            run.HEADER + SUBJECT.format(model=json.dumps(model, ensure_ascii=False)))
    run.replay_parts(lean, lib, job, data, RESULT, AUDIT)
    print(f"experimental constrained refinement, uncounted: {entry}::{model}")


def checked(lib: Path, job: Path, spock: Path, dump: Path, entry: str, model: str) -> None:
    subprocess.run([spock, "check", entry, "--model", model, "--no-cache"], cwd=run.ROOT, check=True)
    prove(lib, job, dump, entry, model)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental-within-rank", action="store_true", required=True)
    for name in ("lib", "job", "spock", "dump"):
        parser.add_argument(name, type=Path)
    parser.add_argument("source")
    parser.add_argument("model")
    args = parser.parse_args()
    try:
        checked(args.lib.resolve(), args.job.resolve(), args.spock.resolve(), args.dump.resolve(),
                args.source, args.model)
    except (run.check.Refusal, subprocess.CalledProcessError) as error:
        sys.exit(f"no proof: {error}")


if __name__ == "__main__":
    main()
