"""Transport only. The real CLI and verifier run with a disposable Lean process double."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch


def guard(args: list, *, cwd: Path, capture_output: bool) -> subprocess.CompletedProcess:
    leaf = Path(args[-1])
    if not capture_output or Path(args[2]).name != "lane_lean.py":
        raise ValueError("unexpected process")
    # Verify the actual installed import order, including renamed templates.
    for line in (cwd / leaf).read_text().splitlines():
        if line.startswith("import "):
            module = Path(*line.split()[1].split(".")).with_suffix(".olean")
            if not (cwd / module).is_file() and not (Path("modules") / module).is_file():
                raise ValueError(f"{leaf}: missing import {module}")
    if "-o" in args:
        Path(args[args.index("-o") + 1]).touch()
    if leaf.stem == "DriverProbe":
        (cwd / "proposal.json").write_text(json.dumps(dict(outcome="candidate")))
    if leaf.stem == "DriverUniversal":
        claim = dict(entry="publish.spock", selection="workers", carrier="Worker", anchor=2,
                     stem="w", generated=0, deadlock=True, invariants=[["State", "recorded"]],
                     assumptions=[], inductive=[])
        (cwd / "claim.json").write_text(json.dumps(claim))
    failed = leaf.stem == "FamilyPublishSafe" and Path("stop").exists()
    status = dict(exit=int(failed), stop_reason=None, mode="direct", peak_bytes=1234, wall=1.5)
    return subprocess.CompletedProcess(args, int(failed), b"", json.dumps(status).encode())


def transport(installation: Path, root: Path) -> None:
    from blind_evidence import wire
    from blind_review import verify
    from cohort_induction import installed_tools
    from driver import decode, digest, encode, require
    from driver_cases import contains
    from production_cases import PUBLISH, cases, certify

    print("TRANSPORT ONLY, no Lean proofs", flush=True)
    stage = root / "installation"
    stage.mkdir()
    # Resolve the executable to this disposable bundle, even on macOS.
    shutil.copy(installation / "spock", stage)
    tools = stage / "proof-only"
    tools.mkdir()
    for item in (installation / "proof-only").iterdir():
        if item.name == "driver.py":
            shutil.copy(item, tools / "worker.py")
        elif item.suffix == ".lean":
            shutil.copy(item, tools)
        else:
            (tools / item.name).symlink_to(item)
    shutil.copy(__file__, tools / "driver.py")
    cases(stage, root / "replay")
    # Exercise both user-facing recipes in the disposable installation only.
    saved = root / "publish.json"
    command = ["just", "experimental-production-recheck", stage, saved]
    run = subprocess.run(["just", "certify", stage], capture_output=True, check=True)
    saved.write_bytes(run.stdout)
    report = json.loads(run.stdout)
    checked = subprocess.run([*command, root / "saved"], capture_output=True, check=True)
    require(report["evidence"]["receipt"].encode() in checked.stdout, "wrong saved receipt")
    del report["artifact"]["production"]
    saved.write_text(json.dumps(report))
    refused = subprocess.run([*command, root / "stripped"], capture_output=True)
    require(refused.returncode != 0 and b"expected a production-backed family receipt" in refused.stderr,
            "accepted a saved report missing production evidence")
    # The original isolated entry point must reject before invoking any guard.
    packet = decode((root / "replay/packet.json").read_bytes())
    packet["request"]["identity"]["tools"] = installed_tools(installation)
    packet["artifact"]["production"]["request"] = digest(encode(packet["request"]))
    packet["artifact"]["production"]["model"] = "elsewhere"
    result = verify(installation / "proof-only", wire(packet), root / "wrong-model")
    require(result.returncode != 0 and not result.stdout
            and b"ValueError: wrong production binding" in result.stderr,
            f"isolated verifier failed to reject the wrong model: {result.stderr[-500:]!r}")
    (tools / "stop").touch()
    contains(certify(stage, PUBLISH, 150)["error"], "FamilyPublishSafe exit 1")
    (tools / "stop").unlink()
    with (tools / "FamilyElabSafe.lean").open("ab") as template:
        template.write(b"\n")
    contains(certify(stage, PUBLISH, 150)["error"], "stale production template")


if __name__ == "__main__":
    if Path(__file__).name == "driver.py":
        sys.path.insert(0, str(Path.cwd()))
        import worker
        sys.modules["driver"] = worker
        with patch.object(subprocess, "run", guard):
            worker.main(sys.argv[1])
    else:
        with TemporaryDirectory(dir="/private/tmp") as tmp:
            transport(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
