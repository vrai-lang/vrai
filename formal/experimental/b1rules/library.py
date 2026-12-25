"""Compile the pinned scalar library in parallel, for the rules only.

../b1provider/build.py makes the library of the installed checker, one module at a time under
the Ops lane guard. This makes the same 419 objects from the same pinned sources without that
guard, on a developer machine or a hosted runner. Every object must equal its pin.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b1provider"))
import build  # noqa: E402

# bin/lean of stock Lean 4.37.0 on macOS arm64, which made the pins, and on Linux x86-64.
COMPILERS = (
    build.COMPILER,
    "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490",
)
IMPORT = re.compile(r"^(?:public |private |meta )*import (?:all )?(\S+)", re.MULTILINE)


def compiler(lean: Path) -> None:
    """Refuse a Lean binary other than the two that are known to make these objects."""
    actual = build.sha256(lean.read_bytes()).hexdigest()
    if actual not in COMPILERS:
        raise ValueError(f"{lean}: unknown compiler {actual}")


def compile_one(m: build.Module, src: Path, lib: Path, lean: Path) -> None:
    target = lib / f"{m.stem}.olean"
    target.parent.mkdir(parents=True, exist_ok=True)
    # The flags of build.py that can change an object or its acceptance.
    flags = [] if m.commit == build.B0 else ["-s65536", "-DwarningAsError=true"]
    run = subprocess.run(
        [lean, "-j1", "-M7000", *flags, "-o", target, f"{m.stem}.lean"],
        cwd=src,
        env={**os.environ, "LEAN_PATH": str(lib)},
        capture_output=True,
        text=True,
    )
    if run.returncode:
        raise ValueError(f"{m.module} failed\n{run.stdout}{run.stderr}")
    build.pinned(target, m.object)


def compile_all(src: Path, lib: Path, lean: Path, jobs: int) -> None:
    """Start a module once every project module that it imports has its pinned object."""
    todo = build.inventory()
    names = {m.module for m in todo}
    needs = {
        m.module: names & set(IMPORT.findall((src / f"{m.stem}.lean").read_text("utf-8")))
        for m in todo
    }
    done: set[str] = set()
    running: dict[Future[None], str] = {}
    with ThreadPoolExecutor(jobs) as pool:
        while todo or running:
            ready = [m for m in todo if needs[m.module] <= done][: jobs - len(running)]
            for m in ready:
                todo.remove(m)
                running[pool.submit(compile_one, m, src, lib, lean)] = m.module
            if not running:
                raise ValueError(f"no order for {[m.module for m in todo]}")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(future)
                future.result()
                done.add(name)
                print(f"checked {len(done)}/{len(names)} {name}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="a new directory")
    parser.add_argument("lean", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    out, lean = args.out.absolute(), args.lean.absolute()
    compiler(lean)
    modules = build.inventory()
    sources = build.reconstruct(HERE.parents[2], modules)
    out.mkdir()
    with TemporaryDirectory(prefix="b1library-") as scratch:
        src = Path(scratch)
        for name, data in sources.items():
            (src / name).parent.mkdir(parents=True, exist_ok=True)
            (src / name).write_bytes(data)
        compile_all(src, out, lean, args.jobs)
    build.check_tree(out, {f"{m.stem}.olean": m.object for m in modules})
    print(f"library verified {build.LIBRARY}")


if __name__ == "__main__":
    main()
