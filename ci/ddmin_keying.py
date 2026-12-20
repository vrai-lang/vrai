"""Exercise both installed certification paths on the inline property in ddmin."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE = Path("spock/specs/ddmin.spock")
MODELS = ("ddmin_monotone", "ddmin_stateful", "ddmin_dual_minimal", "ddmin_tight_budget")
STRICT = ("--experimental-certified-run", "--experimental-require-certification")


def malformed(spock: Path) -> None:
    # Only the test subprocess sees this wrapper. Run the real collector, then remove
    # one required field from its packet before the CLI can send it to the checker.
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        wrapper = root / "python3"
        wrapper.write_text(f"""#!{sys.executable}
import json, subprocess, sys
out = subprocess.check_output([sys.executable, *sys.argv[1:]])
report = json.loads(out)
packet = json.loads(report["artifact"])
del packet["cached"]
report["artifact"] = json.dumps(packet)
print(json.dumps(report))
""")
        wrapper.chmod(0o700)
        source = root / "pass.spock"
        source.write_text("""struct S { n: 0..=1 }
impl S {
    action init() -> S { S { n: 0 } }
    action next(self) -> S { self }
    fn ok(self) -> Bool { self.n <= 1 }
}
model m { init = S::init; next = S::next; invariants = [S::ok]; }
""")
        run = subprocess.run(
            [spock, "check", source, "--model", "m", *STRICT],
            env={**os.environ, "PATH": str(root) + os.pathsep + os.environ["PATH"]},
            stdout=subprocess.PIPE, text=True, timeout=60,
        )
        out = json.loads(run.stdout)
        assert run.returncode == out["exit"] == 150 and out["verdict"] == "evidence_failure", out
        assert out["engine"]["exit"] == 0 and out["evidence"] is None, out
        assert out["error"] == "artifact lacks program or cached", out
        print("strict: removed cached from a passing engine packet, evidence_failure (150)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("strict", "proof"))
    parser.add_argument("spock", type=Path)
    args = parser.parse_args()
    spock = args.spock.resolve(strict=True)
    proof = args.mode == "proof"
    flags = ("--experimental-certify",) if proof else STRICT
    if not proof:
        malformed(spock)
    expression = b"eventually(ConcreteState::is_done)"
    lo = SOURCE.read_bytes().index(expression)
    site = {"file": SOURCE.name, "lo": lo, "hi": lo + len(expression)}
    failures = []
    for model in MODELS:
        run = subprocess.run(
            [spock, "check", SOURCE.resolve(), "--model", model, *flags],
            stdout=subprocess.PIPE, text=True, timeout=60,
        )
        out = json.loads(run.stdout)
        if run.returncode != 15:
            failures.append(f"{model}: expected 15, got {run.returncode}: {out.get('error')}")
            continue
        assert out["exit"] == 15 and out["verdict"] == "incomplete", out
        report = out["evidence"]
        rows = report["claims"]
        if proof:
            assert out["attempts"] == [] and out["artifact"] is None, out
            assert report["engine"] == "not_run" and report["receipt"] is None, report
            assert report["conclusion"]["status"] == rows[-1]["status"] == "unsupported", report
            keys = [row["subject"]["key"] for row in rows]
        else:
            assert out["engine"] is None and report["certified_claims"] == 0, out
            assert report["certification"]["status"] == "unsupported", report
            assert rows[-1]["certified"]["status"] == "unsupported", report
            keys = [row["key"] for row in rows]
            assert report["certification"]["affected"] == [keys[-1]], report
        assert [key["kind"] for key in keys] == ["invariant"] * 3 + ["step_property", "temporal"], keys
        key = keys[-1]
        assert key["model"]["binding"]["model"] == model and key["model"]["entry"] == SOURCE.name, key
        assert key["occurrence"] == 4 and key["origin"] == {"source": {"site": site}}, key
        assert key["name"] == {"inline_temporal": 0}, key
        print(f"{args.mode} {model}: unsupported (15), occurrence 4, property 0, {site}")
    if failures:
        raise SystemExit("\n".join(failures))


if __name__ == "__main__":
    main()
