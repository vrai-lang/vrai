"""Compile both certificate writers, as `v11_sym/native.py` does for `SymHint`.

    python3 -B native.py BUILD OUT LEAN

BUILD holds the library that build.py makes. The programs are OUT/symhint and OUT/progresshint. Only check.py runs them,
and only to get certificates, so nothing here is trusted.
"""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAIN = ("ProgressHint", "F0.V11.Sym.Make.progressMain")

if __name__ == "__main__":
    build, out, lean = (Path(x).resolve() for x in sys.argv[1:4])
    link = runpy.run_path(str(HERE.parent / "v11_sym/native.py"))["link"]
    v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
    runpy.run_path(str(HERE / "build.py"))["roots"](v11)
    for main in (("SymHint", "F0.V11.Sym.Make.main"), MAIN):
        print(link(build / "src", build / "lib", sorted(v11["closure"]([main[0]])), out, lean, main=main))
