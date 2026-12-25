"""Compile the ranking writer to a program, as `v11_sym/native.py` does for `SymHint`.

    python3 -B native.py BUILD OUT LEAN

BUILD holds a library made by build.py. The program is OUT/rankhint. Only `rank.py` runs it, and only to get a
certificate, so nothing here is trusted. OUT may be the directory of `symhint`, whose objects are used again.
"""
import os
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
MAIN = "import RankHint\ndef main := F0.V11.Sym.Make.rankMain\n"


def native(build: Path, out: Path, lean: Path, jobs: int = 8) -> Path:
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    runpy.run_path(str(HERE / "build.py"))["roots"](v11)
    modules = sorted(v11["closure"](["RankHint"]))
    out.mkdir(parents=True, exist_ok=True)
    (out / "RankHintMain.lean").write_text(MAIN)
    env = dict(os.environ, LEAN_PATH=str(build / "lib"))

    def compile_one(module: str) -> Path:
        main = module == "RankHintMain"
        root = out if main else build / "src"  # Lean names the module by the path from the working directory
        source = root / (module.replace(".", "/") + ".lean")
        c, o = out / f"{module}.c", out / f"{module}.o"
        stale = not c.exists() or c.stat().st_mtime_ns < source.stat().st_mtime_ns
        if stale:
            subprocess.run([lean, "-j1", "-s65536", "-c", c, source.relative_to(root)], cwd=root, env=env, check=True,
                           stdout=subprocess.DEVNULL)
        if stale or not o.exists():
            subprocess.run([lean.parent / "leanc", "-c", "-O2", "-o", o, c], check=True)
        return o

    with ThreadPoolExecutor(limited(jobs)) as pool:
        objects = list(pool.map(compile_one, [*modules, "RankHintMain"]))
    program = out / "rankhint"
    subprocess.run([lean.parent / "leanc", "-o", program, *objects], check=True)
    return program


if __name__ == "__main__":
    print(native(*(Path(x).resolve() for x in sys.argv[1:4])))
