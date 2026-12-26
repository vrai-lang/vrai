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
    writers = {"proposerankedmap": ("ProposeRankedMap", "F0.V11.Sym.Make.proposeRankedMap"), **check.WRITERS}
    base["build"](out, lean, ["RankedMapInput", "SymRead", "RankAudit", *(m for m, _ in writers.values())], jobs)
    native = runpy.run_path(str(HERE.parent / "v11_sym/native.py"))
    for name, (module, main) in writers.items():
        modules = sorted(base["closure"]([module]))
        program = native["link"](out / "src", out / "lib", modules, out / "bin", lean, jobs, (module, main))
        # The CLI calls each writer by its registered name, even when its module has a different name.
        program.rename(out / "bin" / name)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), int(sys.argv[2]))
