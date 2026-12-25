"""Compile the certificate writer to a program. The interpreter runs it too, but far slower.

    python3 -B native.py BUILD OUT LEAN

BUILD holds a library made by build.py. The program is OUT/symhint. Only `prove.py` and `cli/check.py` run it, and
only to get a certificate, so nothing here is trusted.
"""
import os
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
F0 = HERE.parents[1]
MAIN = "import SymHint\ndef main := F0.V11.Sym.Make.main\n"


def link(src: Path, lib: Path, modules: list[str], out: Path, lean: Path, jobs: int = 8) -> Path:
    """The program from these modules, whose sources are in `src` and whose .olean files are in `lib`."""
    out.mkdir(parents=True, exist_ok=True)
    (out / "SymHintMain.lean").write_text(MAIN)
    env = dict(os.environ, LEAN_PATH=str(lib))

    def compile_one(module: str) -> Path:
        rel = module.replace(".", "/")
        source = out / "SymHintMain.lean" if module == "SymHintMain" else src / f"{rel}.lean"
        c = out / f"{module}.c"
        stale = not c.exists() or c.stat().st_mtime_ns < source.stat().st_mtime_ns
        if stale:
            # Lean names the module by the path from the working directory.
            root = out if module == "SymHintMain" else src
            subprocess.run([lean, "-j1", "-s65536", "-c", c, source.relative_to(root)], cwd=root, env=env,
                           check=True, stdout=subprocess.DEVNULL)
        o = out / f"{module}.o"
        if stale or not o.exists():
            subprocess.run([lean.parent / "leanc", "-c", "-O2", "-o", o, c], check=True)
        return o

    with ThreadPoolExecutor(jobs) as pool:
        objects = list(pool.map(compile_one, [*modules, "SymHintMain"]))
    program = out / "symhint"
    subprocess.run([lean.parent / "leanc", "-o", program, *objects], check=True)
    return program


def native(build: Path, out: Path, lean: Path, jobs: int = 8) -> Path:
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")
    return link(build / "src", build / "lib", sorted(v11["closure"](["SymHint"])), out, lean, jobs)


if __name__ == "__main__":
    print(native(*(Path(x).resolve() for x in sys.argv[1:4])))
