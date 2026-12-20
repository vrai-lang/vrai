"""Independent, build-free #585 controls. No search or Lean process runs here."""
from __future__ import annotations

from contextlib import contextmanager, redirect_stderr
from io import StringIO
import json
from pathlib import Path
import runpy
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from typing import Iterator

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE / "rust_search_stage.py"))


@contextmanager
def rejected(label: str, reason: str) -> Iterator[None]:
    try:
        yield
    except ValueError as error:
        if reason not in str(error):
            raise AssertionError(f"{label}: unexpected failure {error}") from error
        print(f"rejected {label}")
    else:
        raise AssertionError(f"accepted {label}")


def source_cases(work: Path) -> None:
    reviewed = STAGE["reviewed"]
    reviewed(work)
    for leaf in ("RustSearchVerify.lean", "RustSearchReadiness.lean", "rust_search_check.py",
                 "src/RustSearchLinks.lean", "src/SemOutcome.lean",
                 "src/Pipeline/Lowering/Check.lean", "edges.json"):
        file = work / leaf
        original = file.read_bytes()
        file.write_bytes(b"import RustSearchQuote\n" if leaf.endswith(".lean") else b"{}\n")
        try:
            with rejected(f"substituted {leaf}", "reviewed consumer sources differ"):
                reviewed(work)
        finally:
            file.write_bytes(original)
    reviewed(work)


def import_cases(work: Path) -> None:
    audit = runpy.run_path(str(work / "rust_search_check.py"))["imports"]
    edges = json.loads((work / "edges.json").read_bytes())
    fixture = "Pipeline.Surface.GenG.LostUpdate"
    for final in (False, True):
        path = work / ("verified-imports.json" if final else "loaded.json")
        rows = list(edges.items())
        if final:
            rows.append(("RustSearchReadiness", ["RustSearchQuote"]))
        path.write_text(json.dumps(rows))
        audit(work, final)
        for label, changed in [
            ("lost module", rows[1:]),
            ("fixture module", [*rows, (fixture, [])]),
            ("probe edge", [(rows[0][0], ["RustSearchProbes"]), *rows[1:]]),
            ("shadowed edge", [(rows[0][0], [fixture]), *rows]),
        ]:
            path.write_text(json.dumps(changed))
            with rejected(f"{path.name} {label}", "compiled consumer import"):
                audit(work, final)


def process_cases(work: Path) -> None:
    # Feed only the diagnostic reader. These records cannot run a verifier
    # or create a candidate, a claim, or a certification marker.
    audit = runpy.run_path(str(work / "rust_search_check.py"))["audit_process"]
    endpoint = "'F0029.RustSearch.Run.verified'"
    line = endpoint + " depends on axioms: [propext, Classical.choice, Quot.sound]"
    status = dict(mode="direct", exit=0, stop_reason=None, wall=0, peak_bytes=0)

    def read(code: int, output: str, **changes: object) -> None:
        record = json.dumps({**status, **changes}).encode()
        with redirect_stderr(StringIO()):
            audit(CompletedProcess([], code, output.encode(), record), "RustSearchVerify", False)

    read(0, line)
    for label, code, output, reason in [
        ("killed proof", -9, line, "exit -9"),
        ("failed proof", 1, line, "exit 1"),
        ("missing endpoint", 0, "", "missing or repeated"),
        ("duplicate endpoint", 0, line + "\n" + line, "missing or repeated"),
        ("endpoint mentioned in diagnostic", 0, "error: " + line, "unexpected endpoint"),
        ("nonstandard axiom", 0, line.replace("propext", "other"), "unexpected endpoint"),
        ("unchecked proof", 0, line.replace("propext", "sorryAx"), "unchecked declaration"),
    ]:
        with rejected(label, reason):
            read(code, output)
    for change in [dict(mode="slean-feedback"), dict(exit=1), dict(exit=False),
                   dict(stop_reason="CPU limit")]:
        with rejected(f"contradictory guard status {change}", "guard did not complete"):
            read(0, line, **change)
    if (work / "claim.json").exists():
        raise AssertionError("diagnostics issued a claim")


def main() -> None:
    with TemporaryDirectory(dir="/private/tmp") as tmp:
        work = Path(tmp)
        with TemporaryDirectory(dir="/private/tmp") as archive:
            STAGE["sources"](Path(archive), work)
        source_cases(work)
        import_cases(work)
        process_cases(work)


if __name__ == "__main__":
    main()
