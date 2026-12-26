"""Build only the modules used by the ranked map experiment."""
import runpy
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cli"))
import check  # noqa: E402


def build(out: Path, jobs: int) -> None:
    base = runpy.run_path(str(HERE.parent / "v11/build.py"))
    base["ROOTS"][:0] = [HERE, HERE.parent / "v11_within_rank",
                         *(check.HERE / d for d, _ in check.GROUPS)]
    lean = check.compiler()
    writers = [("ProposeRankedMap", "F0.V11.Sym.Make.proposeRankedMap"), *check.WRITERS.values()]
    base["build"](out, lean, ["RankedMapInput", "SymRead", "RankAudit", "Select", "V11FairRefineQuote",
                              "V11TemporalSplit", "V11StepFast", *(m for m, _ in writers)], jobs)
    native = runpy.run_path(str(HERE.parent / "v11_sym/native.py"))
    for module, main in writers:
        native["link"](out / "src", out / "lib", sorted(base["closure"]([module])),
                       out / "bin", lean, jobs, (module, main))


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), int(sys.argv[2]))
