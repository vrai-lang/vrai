"""Compile the B1 action rules against the pinned scalar library, and audit their axioms."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "b1provider"))
import build  # noqa: E402
from library import compiler  # noqa: E402

P2 = ("ScalarExtension", "ScalarPair", "ScalarCompile")
MODULES = (
    "ActionRules",
    "RecordRule",
    "ActionReader",
    "ScalarReaders",
    "ProgramRule",
    "ProducerRule",
    "Models",
    "Controls",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'(\S+)' depends on axioms: \[([^\]]*)\]")

SPECS = ROOT / "spock/specs"
CALLS = "any { self.bump(), self.bump(), self.flip() }"
# Graph name, source file, and the one exact change of a control.
GRAPHS: tuple[tuple[str, Path, tuple[str, str] | None], ...] = (
    ("die_hard", SPECS / "die_hard.spock", None),
    ("die_hard_guard", SPECS / "die_hard.spock", ("m < n", "n < m")),
    ("handshake", SPECS / "two_phase_handshake.spock", None),
    (
        "handshake_guard",
        SPECS / "two_phase_handshake.spock",
        ("self.p != self.c", "self.p == self.c"),
    ),
    ("hour_clock", SPECS / "hour_clock.spock", None),
    ("calls", HERE / "calls.spock", None),
    (
        "calls_order",
        HERE / "calls.spock",
        (CALLS, "any { self.flip(), self.bump(), self.bump() }"),
    ),
    ("calls_once", HERE / "calls.spock", (CALLS, "any { self.bump(), self.flip() }")),
    ("calls_fault", HERE / "calls.spock", ("7 % self.a in", "7 % 2 in")),
    (
        "calls_forward",
        HERE / "calls.spock",
        ("Self { ..self, on: !self.on }", "self.divide()"),
    ),
    (
        "calls_recursive",
        HERE / "calls.spock",
        (CALLS, "any { self.bump(), self.some() }"),
    ),
)


def export(exporter: Path, work: Path) -> None:
    """Write each graph from the file as it is, or from a copy with one change."""
    for name, source, change in GRAPHS:
        text = source.read_text(encoding="utf-8")
        if change:
            if text.count(change[0]) != 1:
                raise ValueError(f"{name}: expected one {change[0]!r} in {source}")
            text = text.replace(*change)
        folder = work / f"{name}-source"
        folder.mkdir()
        (folder / source.name).write_text(text, encoding="utf-8")
        graph = subprocess.check_output(
            [exporter, "--inventory", source.name], cwd=folder
        )
        (work / f"{name}.json").write_bytes(graph)


def audit(name: str, output: str) -> int:
    """Every audited theorem uses only Lean's three standard axioms."""
    found = AUDIT.findall(output)
    if not found:
        raise ValueError(f"{name}: no axiom audit")
    for theorem, axioms in found:
        extra = {a.strip() for a in axioms.split(",")} - AXIOMS
        if extra:
            raise ValueError(f"{theorem}: unexpected axioms {sorted(extra)}")
    return len(found)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="output of b1provider/build.py")
    parser.add_argument("lean", type=Path)
    parser.add_argument("exporter", type=Path, help="surface_ast_dump")
    args = parser.parse_args()
    library, lean = args.library.absolute(), args.lean.absolute()
    compiler(lean)
    pins = {m.stem + ".olean": m.object for m in build.inventory()}
    build.check_tree(library, pins)
    # Lean takes the first match on its path. A clash makes an import cycle and exhausts memory.
    if clash := {f"{name}.olean" for name in P2 + MODULES} & pins.keys():
        raise ValueError(f"names of the pinned library: {sorted(clash)}")
    with TemporaryDirectory(prefix="b1rules-") as scratch:
        work = Path(scratch)
        export(args.exporter.absolute(), work)
        for name in P2 + MODULES:
            source = (HERE.parent / "p2" if name in P2 else HERE) / f"{name}.lean"
            (work / source.name).write_bytes(source.read_bytes())
            run = subprocess.run(
                [
                    lean,
                    "-j1",
                    "-M4096",
                    "-s65536",
                    "-DwarningAsError=true",
                    "-o",
                    f"{name}.olean",
                    source.name,
                ],
                cwd=work,
                env={**os.environ, "LEAN_PATH": f"{work}:{library}"},
                capture_output=True,
                text=True,
            )
            if run.returncode:
                sys.exit(f"{name} failed\n{run.stdout}{run.stderr}")
            audited = audit(name, run.stdout) if name in MODULES else 0
            print(f"checked {name}, {audited} audited", flush=True)
    build.check_tree(library, pins)


if __name__ == "__main__":
    main()
