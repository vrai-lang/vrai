"""For the independent reviewer. Recheck captured packets, without search or an answer key."""

import json
from pathlib import Path
import subprocess

from blind_evidence import Snapshot, damage, observe, wire
from driver import decode, digest, encode, require


def verify(directory: Path, packet: bytes, log: Path) -> subprocess.CompletedProcess:
    result = subprocess.run([directory / "python", "-I", "-B", "driver.py", "verify"],
                            input=packet, cwd=directory, capture_output=True)
    log.with_suffix(".stdout").write_bytes(result.stdout)
    log.with_suffix(".stderr").write_bytes(result.stderr)
    return result


def recheck(directory: Path, packet: bytes, report: dict, work: Path) -> None:
    (work / "packet.json").write_bytes(packet)
    result = verify(directory, packet, work / "recheck")
    require(result.returncode == 0, "verifier failed")
    request = decode(packet)["request"]
    checked = dict(schema="vrai.certification/2", policy="proof_only", scope="surface_and_core",
                   domain=request["domain"], identity=request["identity"], conclusion=report["conclusion"])
    expected = dict(receipt=digest(packet), requests=request["requests"],
                    mandatory=request["mandatory"], checked=checked)
    require(encode(decode(result.stdout)) == encode(expected) and expected["receipt"] == report["receipt"],
            "recheck disagrees with captured result")


def reject(directory: Path, packet: bytes, work: Path) -> None:
    work.mkdir()
    data = decode(packet)
    changed = damage(data)
    raw = wire(dict(data, artifact=changed))
    (work / "candidate.json").write_bytes(encode(changed))
    (work / "selection").write_text(changed["selection"])
    (work / "surface.json").write_bytes(encode(changed["surface"]))
    result = verify(directory, raw, work / "corrupt")
    require(result.returncode != 0 and not result.stdout and b"FiniteVerify exit 1:" in result.stderr,
            "expected a failed finite proof without a receipt")
    # An exit alone cannot distinguish a false claim from a resource failure.
    # Check readiness and falsity together on the same well-formed bad artifact.
    runner = (directory / "runner").read_text().strip()
    subprocess.run(["just", "experimental-rejection", runner, directory / "modules", work],
                   check=True, cwd=Path(__file__).resolve().parent)
    log = (work / "FiniteReject.log").read_text()
    require("'F0029.Finite.Reject.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]"
            in log, "unexpected rejection proof assumptions")


def review(installation: Path, seal: str, out: Path,
           suite: dict, tools: dict, runs: list[Snapshot]) -> None:
    directory = installation / "proof-only"
    out.mkdir(mode=0o700)
    checks, failed, controls = [], [], {}
    for case, snapshot in zip(suite["cases"], runs, strict=True):
        name = case["id"]
        work = out / name
        work.mkdir()
        try:
            row, packet = observe(installation, tools, case, snapshot)
            if packet is None:
                checks.append(dict(id=name, status=row["status"], reason=row["reason"]))
                continue
            report = json.loads(snapshot.stdout)["evidence"]
            recheck(directory, packet, report, work)
            checks.append(dict(id=name, status="rechecked", receipt=digest(packet)))
            status = row["status"]
            if (row["strategy"] == "finite" and status in ("safe", "violation")
                    and "constraints" not in decode(packet)["request"]["mandatory"]):
                size = row.get("states", row.get("trace_states"))
                if status not in controls or size < controls[status][0]:
                    controls[status] = size, name, packet
        except (OSError, ValueError, KeyError, TypeError, IndexError, AttributeError,
                OverflowError, subprocess.SubprocessError) as exc:
            failed.append(dict(id=name, error=str(exc)))
    controls_run, unavailable = [], []
    if suite["track"] == "finite":
        for status in ("safe", "violation"):
            if status not in controls:
                unavailable.append(status)
                continue
            try:
                _, name, packet = controls[status]
                reject(directory, packet, out / name / "negative")
                controls_run.append(dict(id=name, kind=status))
            except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
                failed.append(dict(control=status, error=str(exc)))
    summary = dict(capture_sha256=seal, checks=checks, rejected=controls_run,
                   unavailable=unavailable, failures=failed)
    (out / "review.json").write_bytes(encode(summary))
    require(not failed, f"review failures: {failed}")
    print("Packets rechecked", sum(c["status"] == "rechecked" for c in checks),
          "of", len(runs), "corruption controls", len(controls_run))
    if unavailable:
        print("No eligible packet for", ", ".join(unavailable), "corruption controls. No credit.")
