"""Compile the untrusted programs of the automatic proposer.

    python3 -B native.py BUILD OUT LEAN

BUILD holds a library made by `../build.py`. The programs are OUT/symhint, OUT/probe, OUT/rankhint and OUT/request. The first
three are those of their own lanes, unchanged. No proof depends on any of them.
"""
import os
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SYM = HERE.parent
MAIN = "import Request\ndef main := F0.V11.Sym.Make.Request.main\n"


def native(build: Path, out: Path, lean: Path) -> Path:
    synthesis = runpy.run_path(str(SYM / "synthesis/native.py"))
    synthesis["native"](build, out, lean)
    runpy.run_path(str(SYM.parent / "v11_rank/native.py"))["native"](build, out, lean)
    env = dict(os.environ, LEAN_PATH=f"{build / 'lib'}:{out}")
    (out / "Request.lean").write_bytes((HERE / "Request.lean").read_bytes())
    (out / "RequestMain.lean").write_text(MAIN)
    mine = [synthesis["compiled"](lean, env, out, name) for name in ("Request", "RequestMain")]
    mains = ("SymHintMain", "ProbeMain", "RankHintMain", "Request", "RequestMain")
    others = [x for x in sorted(out.glob("*.o")) if x.stem not in mains]
    extra = [synthesis["module"](build, out, lean, env, name) for name in needed({x.stem for x in others})]
    subprocess.run([lean.parent / "leanc", "-o", out / "request", *others, *extra, *mine], check=True)
    return out


def needed(have: set[str]) -> list[str]:
    """What `Request` imports and the other programs do not."""
    v11 = runpy.run_path(str(SYM.parent / "v11/build.py"))
    runpy.run_path(str(SYM.parent / "v11_rank/build.py"))["roots"](v11)
    return sorted(set(v11["closure"](["RankSym", "RankingStatementV11"])) - have)


if __name__ == "__main__":
    print(native(*(Path(x).resolve() for x in sys.argv[1:4])))
