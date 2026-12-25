"""Compile the two untrusted programs of this lane: the unchanged certificate writer, and the questions of `Probe.lean`.

    python3 -B native.py BUILD OUT LEAN

BUILD holds a library made by `../build.py`. The programs are OUT/symhint and OUT/probe. No proof depends on either.
"""
import os
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SYM = HERE.parent
MAIN = "import Probe\ndef main := F0.V11.Sym.Make.Probe.main\n"


def compiled(lean: Path, env: dict[str, str], cwd: Path, name: str) -> Path:
    """The object of NAME.lean in `cwd`, and its .olean beside it."""
    subprocess.run([lean, "-j1", "-s65536", "-M6000", "-DwarningAsError=true", "-o", f"{name}.olean", "-c", f"{name}.c",
                    f"{name}.lean"], cwd=cwd, env=env, check=True)
    subprocess.run([lean.parent / "leanc", "-c", "-O2", "-o", f"{name}.o", f"{name}.c"], cwd=cwd, check=True)
    return cwd / f"{name}.o"


def native(build: Path, out: Path, lean: Path) -> Path:
    writer = runpy.run_path(str(SYM / "native.py"))["native"](build, out, lean)
    # The library, and Probe.olean for the main module.
    env = dict(os.environ, LEAN_PATH=f"{build / 'lib'}:{out}")
    (out / "Probe.lean").write_bytes((HERE / "Probe.lean").read_bytes())
    (out / "ProbeMain.lean").write_text(MAIN)
    mine = [compiled(lean, env, out, name) for name in ("Probe", "ProbeMain")]
    others = [x for x in sorted(out.glob("*.o")) if x.stem not in ("SymHintMain", "Probe", "ProbeMain")]
    extra = [module(build, out, lean, env, name) for name in needed(build, {x.stem for x in others})]
    subprocess.run([lean.parent / "leanc", "-o", out / "probe", *others, *extra, *mine], check=True)
    return writer


def needed(build: Path, have: set[str]) -> list[str]:
    """What `Probe` imports and the writer does not."""
    v11 = runpy.run_path(str(SYM.parent / "v11/build.py"))
    v11["ROOTS"][:0] = [SYM, SYM.parent / "v11_cert"]
    v11["ROOTS"].append(SYM.parents[1] / "generic")
    return sorted(set(v11["closure"](["V11Search", "V11ConstrainCert"])) - have)


def module(build: Path, out: Path, lean: Path, env: dict[str, str], name: str) -> Path:
    c, o, source = out / f"{name}.c", out / f"{name}.o", Path(f"{name.replace('.', '/')}.lean")
    subprocess.run([lean, "-j1", "-s65536", "-c", c, source], cwd=build / "src", env=env, check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run([lean.parent / "leanc", "-c", "-O2", "-o", o, c], check=True)
    return o


if __name__ == "__main__":
    print(native(*(Path(x).resolve() for x in sys.argv[1:4])))
