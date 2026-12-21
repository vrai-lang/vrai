"""Run the sealed CLI. Keep cost and evidence bound to the same invocation."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from chunk_plan import fingerprint, LIMIT_KIB, WALL


def run(install: Path, file: Path) -> tuple[dict, str]:
    start = time.monotonic()
    done = subprocess.run([install / "spock", "check", "--experimental-certified-run",
                           "--experimental-require-certification", file, "--model", file.stem],
                          capture_output=True, text=True, timeout=1300)
    print("CLI", file.stem, done.returncode, time.monotonic() - start)
    if not done.stdout:
        raise ValueError(done.stderr[-1500:])
    result = json.loads(done.stdout)
    if result["exit"] != done.returncode:
        raise ValueError("exit mismatch")
    return result, done.stderr


def damaged(out: Path, fixture: Path) -> None:
    for leaf in ["front/source/CoreBind.lean", "modules/SourceIndex.olean", "front/source/issue.py",
                 "front/source/ColumnPlan.lean", "modules/ScaleAgreement.olean",
                 "modules/SourceColumns.olean"]:
        with TemporaryDirectory(dir=out) as temp:
            copy = Path(temp) / "install"
            shutil.copytree(out / "install", copy, copy_function=os.link)
            damaged_file = copy / "checker" / leaf
            damaged_file.unlink()  # break the hard link before substituting bytes
            damaged_file.write_bytes(b"changed")
            result, _ = run(copy, fixture)
            if (result["exit"] != 150 or result["verdict"] != "evidence_failure"
                    or result["engine"] is not None or result["evidence"] is not None
                    or "claim" in result or leaf not in result["error"]):
                raise ValueError(f"unexplained acceptance or failure for {leaf}: {result}")
            print("DAMAGE_REJECTED", leaf)


def positive(out: Path, fixture: Path, count: int) -> None:
    install = out / "install"
    result, log = run(install, fixture)
    print(log)
    if (result["exit"] != 0 or result["verdict"] != "certified" or result["error"]
            or result["engine"]["exit"] != 0):
        if result.get("claim") is not None or result.get("evidence") is not None:
            raise ValueError("unexpected evidence on refusal")
        raise ValueError(f"no installed receipt: {str(result.get('error'))[-600:]}")
    claim = result["claim"]
    packet = result["order"]["packet_sha256"]
    identity = result["evidence"]["identity"]
    tools = dict(checker=fingerprint(install / "checker/manifest.json"),
                 spock=fingerprint(install / "spock"),
                 exporter=fingerprint(install / "surface_ast_dump"))
    cost = re.findall(r"^VERIFY_COST (\w+) ([\d.]+) (\d+)$", log, re.M)
    if (claim != dict(input=packet, schema="vrai.rust-search-claim/2", contract="vrai.b0-source/1",
                      model=fixture.stem, run=result["invocation"],
                      result=dict(kind="closure", entries=count))
            or result["order"]["status"] != "eligible" or identity["tools"] != tools
            or identity["invocation"] != claim["run"]
            or identity["certification"]["strategy"] != claim["contract"]
            or len(cost) != 1 or cost[0][0] != packet
            or float(cost[0][1]) > WALL or int(cost[0][2]) > LIMIT_KIB
            or re.findall(r"^CHUNKS_USED (\d+) \d+ (\w+)$", log, re.M) != [(str(count), packet)]):
        raise ValueError(f"unbound or over-budget claim: {claim}, {cost}")
    print("ISSUED", fixture.stem, count, packet, claim["run"], *cost[0][1:])


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    fixture = out / "repo/spock/crates/spock/tests/fixtures/b0_safe.spock"
    positive(out, fixture, 2)
    damaged(out, fixture)
    positive(out, out / "rotation.spock", 625)
