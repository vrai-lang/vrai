"""Check the installed experimental CLIs against the #586 refinement reproducer."""

import argparse
import json
from pathlib import Path
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("strict", "proof"))
    parser.add_argument("spock", type=Path)
    args = parser.parse_args()
    source = Path("spock/crates/spock/tests/refines-keying/refines.spock").resolve(strict=True)
    proof = args.mode == "proof"
    flags = (
        ["--experimental-certify"]
        if proof
        else ["--experimental-certified-run", "--experimental-require-certification"]
    )
    run = subprocess.run(
        [args.spock.resolve(strict=True), "check", source, "--model", "m", *flags],
        stdout=subprocess.PIPE, text=True, timeout=60,
    )
    if run.returncode != 15:
        raise SystemExit(f"{args.mode}: expected unsupported (15), got {run.returncode} {run.stdout}")
    out = json.loads(run.stdout)
    report = out["evidence"]
    assert out["exit"] == 15 and out["verdict"] == "incomplete", out
    if proof:
        assert out["artifact"] is None and out["attempts"] == [], out
        assert report["conclusion"]["status"] == "unsupported", report
        keys = [row["subject"]["key"] for row in report["claims"]]
        assert report["claims"][1]["status"] == "unsupported", report
    else:
        assert out["engine"] is None and report["certified_claims"] == 0, out
        assert report["certification"]["status"] == "unsupported", report
        keys = [row["key"] for row in report["claims"]]
        assert report["claims"][1]["certified"]["status"] == "unsupported", report
    assert [(k["kind"], k["name"], k["occurrence"]) for k in keys] == [
        ("invariant", "S::ok", 0), ("refinement", "abs::main", 1),
    ], keys
    origin = keys[1]["origin"]["refinement"]
    assert origin["mapping"] == "S::as_abs" and origin["position"] == 0, keys
    print(f"{args.mode}: unsupported (15), {json.dumps(keys[1], sort_keys=True)}")


if __name__ == "__main__":
    main()
