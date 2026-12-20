"""Preflight the staged #585 sources before creating the isolated installation."""
from __future__ import annotations

from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = HERE.parent / "f0029"


def check() -> None:
    # Use the paths that the two harnesses will actually open. Keep the
    # host's spelling so a lexical parent lookup cannot regress unnoticed.
    readiness = runpy.run_path(str(FRONT / "rust_search_readiness.py"))
    refusals = runpy.run_path(str(FRONT / "../deadlock/refusals.py"))
    paths = {case[0] for case in readiness["MODELS"].values()}
    paths.update((readiness["SOURCE"], refusals["HANDSHAKE"], refusals["HALT"]))
    for path in sorted(paths):
        if (not path.is_relative_to(ROOT) or path.resolve() != path
                or not path.is_file() or not path.stat().st_size):
            raise ValueError(f"missing or invalid staged specification: {path}")


def controls() -> None:
    check()
    # Independent inventory of inputs, including the two Lost Update
    # selections that share a file. Never remove a file from the checkout.
    specs = ("spock/specs/two_phase_handshake.spock", "spock/specs/lost_update.spock",
             "spock/specs/tcommit.spock", "formal/experimental/deadlock/halt.spock")
    stage = FRONT / "rust_search_stage.py"
    scripts = (stage, FRONT / "rust_search_readiness.py", FRONT / "rust_capture_cases.py",
               ROOT / "spock/crates/spock/src/certified_run.py", HERE / "refusals.py",
               HERE / "installation_specs.py")
    for missing in specs:
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            for path in (*scripts, *(ROOT / name for name in specs if name != missing)):
                target = root / path.relative_to(ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
            out = root / "install"
            child = subprocess.run(
                [sys.executable, "-IB", root / stage.relative_to(ROOT), out],
                cwd=root, env={"PATH": ""}, capture_output=True, text=True, timeout=30)
            expected = f"ValueError: missing or invalid staged specification: {root / missing}"
            if child.returncode != 1 or not child.stderr.rstrip().endswith(expected) or out.exists():
                raise ValueError(f"expected refusal before installation for {missing}, "
                                 f"exit {child.returncode}, output created {out.exists()}: {child.stderr}")
            print(f"rejected missing {missing} before installation")


if __name__ == "__main__":
    controls()
