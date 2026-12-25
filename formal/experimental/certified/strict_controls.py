"""Strict certified-run consumption against the real Lean checker.

The spock-cli tests drive the strict path with checker doubles. These controls run it with the
compiled `certified-check` from `just build`: an accepted pass exits 0, an accepted violation 1,
and a packet the checker itself refuses 150, while the legacy path keeps the search's exit.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STRICT = ["check", "--experimental-certified-run", "--experimental-require-certification"]


def strict(directory: Path, file: Path, model: str) -> tuple[int, dict]:
    result = subprocess.run([directory / "spock", *STRICT, file, "--model", model],
                            capture_output=True, timeout=660)
    sys.stderr.buffer.write(result.stderr)
    return result.returncode, json.loads(result.stdout)


def legacy(directory: Path, file: Path, model: str) -> tuple[int, dict]:
    result = subprocess.run([directory / "spock", "check", "--experimental-certified-run", file,
                             "--model", model], capture_output=True, timeout=660)
    return result.returncode, json.loads(result.stdout)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(f"strict control failed: {message}")


def range_endpoints(directory: Path, root: Path) -> None:
    """#584. The Rust violation at x = 1 must replay in Lean for every spelling."""
    choice = "type Choice = 1..=3;"
    earlier = "type Earlier = 0..2;"
    body = """
struct S { x: Int }
impl S {
    action start() -> S { S { x: 0 } }
    action step(self) -> S { any i: Choice { S { x: i } } }
    fn safe(self) -> Bool { self.x != 1 }
}
spec behavior { init = S::start; next = S::step; }
model demo { spec = behavior; invariants = [S::safe]; }
"""
    for name, first, second in [
        ("reverse", choice, earlier),
        ("inclusive", "type Earlier = 0..=1;", choice),
        ("exclusive", earlier, choice),
    ]:
        file = root / f"{name}.spock"
        file.write_text(f"{first}\n{second}\n{body}")
        old, report = legacy(directory, file, "demo")
        code, out = strict(directory, file, "demo")
        require(old == 12 and report["report"]["outcome"] == {"kind": "invariant", "name": "S::safe"}
                and report["certification"] == "certified"
                and code == 1 and out["verdict"] == "certified_violation"
                and out["engine"]["exit"] == 12,
                f"{name} range: legacy exit {old} {report.get('certification')}, strict exit {code} {out}")
        print(f"{name} range: Rust exit 12, Lean certified the violation")


def main(directory: Path) -> None:
    scalar = (HERE / "../scalar/capture.spock").read_text()
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        (root / "capture.spock").write_text(scalar)
        (root / "fail.spock").write_text(scalar.replace("let x = 1;", "let x = 2;"))
        (root / "ignored.spock").write_text(scalar.replace("deadlock =", "expect = ok; deadlock ="))

        code, out = strict(directory, root / "capture.spock", "demo")
        evidence = out["evidence"] or {}
        require(code == 0 and out["verdict"] == "certified" and evidence.get("outcome") == "complete",
                f"pass: exit {code} {out}")
        print(f"strict pass: exit 0, {evidence['certified_claims']} of "
              f"{evidence['named_claims']} named claims certified")

        code, out = strict(directory, root / "fail.spock", "demo")
        require(code == 1 and out["verdict"] == "certified_violation"
                and out["engine"]["exit"] == 12, f"violation: exit {code} {out}")
        print("strict violation: exit 1, engine exit 12")

        # The real checker refuses an ignored `expect` setting; the legacy path keeps exit 0.
        old, before = legacy(directory, root / "ignored.spock", "demo")
        require(old == 0 and before["certification"] == "uncertified: ignored request [expect]",
                f"legacy refusal: exit {old} {before}")
        code, out = strict(directory, root / "ignored.spock", "demo")
        require(code == 150 and out["verdict"] == "evidence_failure"
                and "ignored request [expect]" in (out["error"] or ""), f"refusal: exit {code} {out}")
        print("strict refusal: exit 150 where legacy exits 0")

        range_endpoints(directory, root)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
