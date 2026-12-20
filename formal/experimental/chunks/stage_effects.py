"""Isolate the effects pilot's semantics from the installed receipt checker."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = (HERE / "effects.rev").read_text().strip()
CORE = "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemVerdict".split()
SEM = "formal/experimental/semantics"


def pinned(path: str) -> bytes:
    return subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=ROOT)


def graph(exporter: Path, fixtures: list[str], name: str, stem: str) -> str:
    path = f"examples/effects/{stem}.spock"
    source = (ROOT / "spock" / path).read_bytes()
    if source != pinned(f"spock/{path}"):
        raise ValueError(f"changed corpus source: {path}")
    raw = subprocess.check_output([exporter, path], cwd=ROOT / "spock")
    canonical = json.dumps(json.loads(raw), sort_keys=True, separators=(",", ":"))
    # Use the exact graph quoted in the pilot, without importing its admission controls.
    definition = f"def {name} : Surface.Graph := source_graph% {json.dumps(canonical)}"
    if [line for line in fixtures if line.startswith(f"def {name} ")] != [definition]:
        raise ValueError(f"export differs from {PIN} SemFixtures.{name}")
    print(stem, "source", hashlib.sha256(source).hexdigest(),
          "graph", hashlib.sha256(canonical.encode()).hexdigest(), flush=True)
    return definition


def stage(exporter: Path, out: Path) -> None:
    if not exporter.is_absolute() or not out.is_absolute() or ":" in str(out):
        raise ValueError("expected absolute exporter and fresh output paths")
    subprocess.run(["git", "merge-base", "--is-ancestor", PIN, "HEAD"], cwd=ROOT, check=True)
    if (ROOT / "formal/Surface/lean-toolchain").read_bytes() != pinned("formal/Surface/lean-toolchain"):
        raise ValueError("toolchain differs from the effects pilot")
    out.mkdir(mode=0o700)
    (out / "Surface").mkdir()
    for leaf in ("Syntax", "Json"):
        (out / f"Surface/{leaf}.lean").write_bytes(pinned(f"formal/Surface/Surface/{leaf}.lean"))
    (out / "ScopeIdentity.lean").write_bytes(pinned("formal/experimental/scope/ScopeIdentity.lean"))
    for leaf in [*CORE, "SemQuote"]:
        (out / f"{leaf}.lean").write_bytes(pinned(f"{SEM}/{leaf}.lean"))
    (out / "firewall.py").write_bytes(pinned(f"{SEM}/firewall.py"))
    for path in HERE.glob("*.lean"):
        with (out / path.name).open("xb") as dest:
            dest.write(path.read_bytes())
    for args in (["--self-test"], [*CORE, "SemChunks"]):
        subprocess.run([sys.executable, "-IB", "firewall.py", *args], cwd=out, check=True)
    # The indexed checker also uses the generic closure and mandatory-check
    # lemmas. Keep quotation, planning, fixtures and controls out of it.
    imports = runpy.run_path(str(out / "firewall.py"))["imports"]
    if imports((out / "IndexedRows.lean").read_text()) != ["SemChunks", "SemVerdict"]:
        raise ValueError("unexpected indexed checker import")
    fixtures = pinned(f"{SEM}/SemFixtures.lean").decode().splitlines()
    lines = ["import SemQuote", "namespace SourceSem.Fixtures",
             graph(exporter, fixtures, "twoCounters", "two_counters"),
             graph(exporter, fixtures, "initOrder", "init_order"),
             "end SourceSem.Fixtures", ""]
    (out / "EffectGraphs.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
