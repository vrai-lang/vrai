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
        if (cwd / "selection").read_text() == "three_rms":
            claim.update(entry="tcommit.spock", selection="three_rms", carrier="RM", anchor=3,
                         stem="r", deadlock=False, invariants=[["State", "consistent"]])
        elif json.loads((cwd / "surface.json").read_bytes())["entry"] == "bounded_publish.spock":
            claim.update(entry="bounded_publish.spock", generated=1)
        (cwd / "claim.json").write_text(json.dumps(claim))
    failed = Path("stop").exists() and leaf.stem == Path("stop").read_text()
    status = dict(exit=int(failed), stop_reason=None, mode="direct", peak_bytes=1234, wall=1.5)
    return subprocess.CompletedProcess(args, int(failed), b"", json.dumps(status).encode())


def transport(installation: Path, root: Path) -> None:
    from blind_evidence import wire
    from blind_review import verify
    from cohort_induction import installed_tools
    from driver import decode, digest, encode, require
    from driver_cases import contains
    from production_cases import PUBLISH, cases, certify, disposable

    print("TRANSPORT ONLY, no Lean proofs", flush=True)
    stage = root / "installation"
    tools = disposable(installation, stage)
    (tools / "driver.py").rename(tools / "worker.py")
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
    # The CLI embeds the canonical input path in settings. Equal source bytes
    # elsewhere must not authenticate the settings for the original path.
    saved = root / "copy.json"
    copied = root / "café" / PUBLISH.name
    copied.parent.mkdir()
    shutil.copy(PUBLISH, copied)
    saved.write_bytes(subprocess.check_output(["just", "certify", stage, copied]))
    command = ["just", "experimental-production-recheck", stage, saved]
    refused = subprocess.run([*command, root / "wrong-path"], capture_output=True)
    require(refused.returncode != 0 and b"wrong production settings" in refused.stderr,
            "accepted settings from another source path")
    subprocess.run([*command, root / "right-path", copied], capture_output=True, check=True)
    saved = root / "tcommit.json"
    saved.write_bytes(subprocess.check_output(["just", "certify", stage,
                                              "../../../spock/specs/tcommit.spock", "three_rms", "RM"]))
    subprocess.run(["just", "experimental-production-recheck", stage, saved, root / "tcommit"],
                   capture_output=True, check=True)
    # The original isolated entry point must reject before invoking any guard.
    packet = decode((root / "replay/packet.json").read_bytes())
    packet["request"]["identity"]["tools"] = installed_tools(installation)
    packet["artifact"]["production"]["request"] = digest(encode(packet["request"]))
    packet["artifact"]["production"]["model"] = "elsewhere"
    result = verify(installation / "proof-only", wire(packet), root / "wrong-model")
    require(result.returncode != 0 and not result.stdout
            and b"ValueError: wrong production binding" in result.stderr,
            f"isolated verifier failed to reject the wrong model: {result.stderr[-500:]!r}")
    for leaf in ("FamilyPublishSafe", "ProductionEndpoints"):
        (tools / "stop").write_text(leaf)
        contains(certify(stage, PUBLISH, 150)["error"], f"{leaf} exit 1")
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
