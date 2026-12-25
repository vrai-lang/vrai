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
MAIN = ("SymHint", "F0.V11.Sym.Make.main")


def link(src: Path, lib: Path, modules: list[str], out: Path, lean: Path, jobs: int = 8,
         main: tuple[str, str] = MAIN) -> Path:
    """The program from these modules, whose sources are in `src` and whose .olean files are in `lib`. `main` is a module
    and its entry point, and the program has its name in small letters."""
    top = main[0] + "Main"
    out.mkdir(parents=True, exist_ok=True)
    (out / f"{top}.lean").write_text("import {}\ndef main := {}\n".format(*main))
    env = dict(os.environ, LEAN_PATH=str(lib))

    def compile_one(module: str) -> Path:
        rel = module.replace(".", "/")
        source = out / f"{top}.lean" if module == top else src / f"{rel}.lean"
        c = out / f"{module}.c"
        stale = not c.exists() or c.stat().st_mtime_ns < source.stat().st_mtime_ns
        if stale:
            # Lean names the module by the path from the working directory.
            root = out if module == top else src
            subprocess.run([lean, "-j1", "-s65536", "-c", c, source.relative_to(root)], cwd=root, env=env,
                           check=True, stdout=subprocess.DEVNULL)
        o = out / f"{module}.o"
        if stale or not o.exists():
            subprocess.run([lean.parent / "leanc", "-c", "-O2", "-o", o, c], check=True)
        return o

    with ThreadPoolExecutor(jobs) as pool:
        objects = list(pool.map(compile_one, [*modules, top]))
    program = out / main[0].lower()
    subprocess.run([lean.parent / "leanc", "-o", program, *objects], check=True)
    return program


def native(build: Path, out: Path, lean: Path, jobs: int = 8) -> Path:
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    v11["ROOTS"][:0] = [HERE, HERE.parent / "v11_cert"]
    v11["ROOTS"].append(F0 / "generic")
    # Asked here and not in `link`: the CLI calls that, and it may read no other file of the repository.
    return link(build / "src", build / "lib", sorted(v11["closure"](["SymHint"])), out, lean, v11["limited"](jobs))


if __name__ == "__main__":
    print(native(*(Path(x).resolve() for x in sys.argv[1:4])))
