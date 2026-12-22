"""Exercise the sealed CLI and independently replay its exact execution packets."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

import ops
from handshake import CONTRACT, IR, SIGNED
from installed import ORDER, binds, require
from issuer import Compiler
from issuer_controls import controls


def check_policy(compiler: Compiler, base: Path, out: Path) -> None:
    for name, policy in {
        "empty": dict(contract=CONTRACT, pending=[], active=[]),
        "unsigned": dict(contract=CONTRACT, pending=[], active=["F0029.RustSearch.Run.verified"]),
        "crossed": dict(contract=CONTRACT, pending=[], active=["F0029.RustSearch.Run.verified"],
                        signedAt="0" * 40),
        "recording": dict(contract="vrai.recording/1", pending=[],
                          active=["F0029.RustSearch.Run.verified"], signedAt=SIGNED),
    }.items():
        work = out / ("policy-" + name)
        work.mkdir(mode=0o700)
        for obj in base.glob("*.olean"):
            if obj.stem != "IssuerAudit":
                shutil.copyfile(obj, work / obj.name)
        (work / "issuer-policy.json").write_text(json.dumps(policy))
        log = work / "policy.log"
        with log.open("wb") as target:
            try:
                compiler.compile(work, "IssuerAudit", target)
            except subprocess.CalledProcessError as exc:
                require(exc.returncode == 1 and "expected the private draft or the signed handshake endpoint"
                        in log.read_text(), "wrong policy failure")
            else:
                raise AssertionError("invalid policy accepted")
        require(not (work / "verified.json").exists() and not (work / "IssuerAudit.olean").exists(),
                "failed audit emitted a verified response")
        print("rejected policy", name, flush=True)


def capture(install: Path, out: Path) -> None:
    out.mkdir(mode=0o700)
    cmd = [install / "spock", "check", "--experimental-certified-run",
           "--experimental-require-certification", ops.SPEC, "--model", "mc"]
    with (out / "report.json").open("wb") as report, (out / "stderr.log").open("wb") as log:
        subprocess.run(cmd, stdout=report, stderr=log, env=dict(os.environ, VRAI_P2_AUDIT="1"),
                       check=True, timeout=1500)
    result = json.loads((out / "report.json").read_bytes())
    raw, = [line.removeprefix(b"p2-packet ") for line in (out / "stderr.log").read_bytes().splitlines()
            if line.startswith(b"p2-packet ")]
    packet = json.loads(raw)
    digest = sha256(raw).hexdigest()
    (out / "rust-run.json").write_bytes(raw)
    (out / "input").write_text(digest)
    parent = json.dumps(packet["requested"]).encode()
    (out / "expected.json").write_bytes(parent)
    claim, evidence = result["claim"], result["evidence"]
    identity, cert = evidence["identity"], evidence["certification"]
    require(result["verdict"] == "certified" and result["exit"] == result["engine"]["exit"] == 0
            and result["order"] == dict(status="eligible", ir_sha256=IR, packet_sha256=digest)
            and claim["input"] == digest == cert["receipt"]
            and identity["tools"]["checker"] == (install / "seal").read_text().strip()
            and claim["run"] == identity["invocation"] == result["invocation"] == packet["requested"]["run"]
            and claim["contract"] == identity["certification"]["strategy"] == CONTRACT
            and claim["schema"] == "vrai.rust-search-claim/3"
            and claim["result"] == dict(kind="closure", entries=4)
            and cert["status"] == "safe" and cert["scope"] == "source_model" and cert["obligations"] == 4,
            "wrong installed receipt")
    ordinary, original = ORDER["execute"](install / "spock", ops.SPEC, "mc", 0)
    require(ordinary == ORDER["stable"](result["engine"]["report"]) and binds(original) == 2
            and binds(packet["program"]) == 0 and len(packet["program"]["terminal_calls"]) == 2
            and [row["key"]["name"] for row in evidence["claims"]] == ["State::inv"]
            and [row["obligation"] for row in evidence["mandatory"]] ==
            ["initialization", "type_checks", "deadlock"]
            and all(row["certified"]["status"] == "established" for row in evidence["mandatory"]),
            "engine or obligations changed")
    print("installed", claim, flush=True)


def replay(install: Path, out: Path) -> None:
    home = install / "checker/handshake"
    work = out / "proof"
    work.mkdir(mode=0o700)
    claim = json.loads((out / "report.json").read_bytes())["claim"]
    answer = runpy.run_path(str(home / "handshake.py"))["verify"](
        work, (out / "rust-run.json").read_bytes(), (out / "expected.json").read_bytes(), claim["input"])
    require(answer == {k: claim[k] for k in ("result", "run", "model", "contract")}, "replay mismatch")
    for obj in (home / "lib").glob("*.olean"):
        if obj.stem in (*ops.MODULES, "IssuerStatement", "B0V1Inventory"):
            shutil.copyfile(obj, work / obj.name)
    shutil.copyfile(out / "input", work / "input")


if __name__ == "__main__":
    install, out, lib, lane, lean = (Path(x).absolute() for x in sys.argv[1:])
    out.mkdir(mode=0o700)
    for label in ("a", "b"):
        capture(install, out / label)
    for label in ("a", "b"):
        replay(install, out / label)
    compiler = Compiler(lib, lane, lean)
    controls(compiler, out / "a/proof", out / "b/proof", out / "controls")
    check_policy(compiler, out / "a/proof", out)
