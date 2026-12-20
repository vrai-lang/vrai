"""#585. Check the installed source verdict against each observed engine result."""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

CASES = runpy.run_path(str(Path(__file__).with_name("rust_capture_cases.py")))
SOURCE = CASES["SOURCE"]
require = CASES["require"]
MODELS = (("one_proc", 0), ("two_procs", 12))


def invoke(directory: Path, model: str) -> dict:
    args = [directory / "spock", "check", "--experimental-certified-run",
            "--experimental-require-certification", SOURCE, "--model", model]
    child = subprocess.run(args, capture_output=True, timeout=1300)
    obj = CASES["parse"](child.stdout)
    require(child.returncode == obj["exit"], f"{model}: exit disagrees with report")
    return obj


def failed(directory: Path, model: str) -> dict:
    obj = invoke(directory, model)
    require(obj["exit"] == 150 and obj["verdict"] == "evidence_failure"
            and obj["evidence"] is None and "claim" not in obj,
            f"{model}: expected evidence failure, got {obj}")
    return obj


def damaged(directory: Path) -> None:
    # Unlink only the test copy, never write through a shared inode.
    for leaf in ("modules/Pipeline/Lowering/Check.olean", "modules/SemOutcome.olean",
                 "front/InstanceRustReaders.lean", "modules/FamilyLookups.olean", "front.json",
                 "front/InstanceRustInputs.lean", "front/InstanceRustParts.lean",
                 "front/InstanceRustProduction.lean", "front/InstanceRustInventory.lean",
                 "RustSearchKernel.lean", "RustSearchVerify.lean", "rust_search_check.py",
                 "sources.sha256", "manifest.json"):
        with TemporaryDirectory(dir=directory.parent) as root:
            copy = Path(root) / "install"
            shutil.copytree(directory, copy, copy_function=os.link)
            (copy / "checker" / leaf).unlink()
            result = failed(copy, "one_proc")
            require(result["engine"] is None and result["error"], f"searched without {leaf}")
            print(f"rejected missing {leaf} before search")


def substitute(copy: Path, original: Path, attack: str) -> None:
    checker = copy / "checker"
    leaf = "RustSearchVerify.lean"
    target = checker / leaf
    if attack == "extra module":
        module = checker / "modules/RustSearchReadiness.olean"
        with module.open("xb") as f:
            f.write((checker / "modules/SemOutcome.olean").read_bytes())
        return
    # The copy shares inodes with the installation. Break each link first.
    target.unlink()
    if attack == "same bytes via symlink":
        target.symlink_to(original / "checker" / leaf)
        return
    require(attack in ("imports only", "resealed imports only"), "unknown control")
    target.write_bytes(b"import RustSearchQuote\n")
    if attack == "resealed imports only":
        manifest = checker / "manifest.json"
        data = CASES["parse"](manifest.read_bytes())
        data["hashes"][leaf] = sha256(target.read_bytes()).hexdigest()
        manifest.unlink()
        manifest.write_text(json.dumps(data, sort_keys=True))
        seal = copy / "seal"
        seal.unlink()
        seal.write_text(sha256(manifest.read_bytes()).hexdigest() + "\n")


def substitutions(directory: Path) -> None:
    pinned = {name: (directory / name).read_bytes() for name in
              ("checker/RustSearchVerify.lean", "checker/manifest.json", "seal")}
    for attack, diagnostic in [
        ("imports only", "checker input changed: RustSearchVerify.lean"),
        ("resealed imports only", "checker manifest differs from installed CLI"),
        ("same bytes via symlink", "checker input changed: RustSearchVerify.lean"),
        ("extra module", "verifier file set changed"),
    ]:
        with TemporaryDirectory(dir=directory.parent) as root:
            copy = Path(root) / "install"
            shutil.copytree(directory, copy, copy_function=os.link)
            substitute(copy, directory, attack)
            require(all((directory / name).read_bytes() == data for name, data in pinned.items()),
                    "control changed original installation")
            result = failed(copy, "two_procs")
            require(result["engine"] is None and diagnostic in result["error"],
                    f"{attack}: unexpected refusal {result}")
            print(f"rejected {attack} before search")


def captures(directory: Path, scratch: Path) -> None:
    runs = {CASES["compare"](directory, scratch, model, code) for model, code in MODELS}
    require(len(runs) == 2, "reused nonce")
    damaged(directory)
    substitutions(directory)


def readiness(directory: Path) -> None:
    runs = set()
    seal = sha256((directory / "checker/manifest.json").read_bytes()).hexdigest()
    for model, code in MODELS:
        start = monotonic()
        result = invoke(directory, model)
        elapsed = monotonic() - start
        strict, verdict = (0, "certified") if code == 0 else (1, "certified_violation")
        require(result["exit"] == strict and result["verdict"] == verdict and result["error"] is None,
                f"{model}: expected {verdict}, got {result.get('error') or result}")
        engine = result["engine"]
        require(engine and engine["exit"] == code and engine["report"]["model"] == model
                and result["files"] == [SOURCE.name], f"lost engine tier: {result}")
        runs.add(result["invocation"])
        report = engine["report"]
        claim = result["claim"]
        evidence = result["evidence"]
        identity = evidence["identity"]
        assumptions = identity["certification"]["assumptions"]
        require(isinstance(assumptions, list), f"{model}: missing declared assumptions")
        require("Lean compiled rustCapture% reading rust-run.json via Json.parse, decode and ToExpr"
                in assumptions, f"{model}: missing compiled input quotation assumption")
        require("Lean compiled #eval rendering of F0029.RustSearch.response into verified.json"
                in assumptions, f"{model}: missing compiled rendering assumption")
        cert = evidence["certification"]
        require(claim["schema"] == "vrai.rust-search-claim/1" and
                evidence["schema"] == "vrai.evidence-report/1" and
                identity["tools"]["checker"] == seal and
                identity["model"]["entry"] == SOURCE.name and
                identity["model"]["binding"]["model"] == claim["model"] == model and
                identity["invocation"] == claim["run"] == result["invocation"] and
                evidence["raw"] == dict(exit=code, cached=False) and
                cert["scope"] == "source_model" and cert["receipt"] == claim["input"],
                f"{model}: engine, source claim or receipt mismatch")
        key, = [row["key"] for row in evidence["claims"]]
        require(key["model"] == identity["model"] and key["occurrence"] == 0 and
                key["name"] == "State::no_lost_update", "wrong source request")
        if code == 0:
            require(report["distinct"] == 3 and report["outcome"]["kind"] == "ok", "wrong closure")
            require(cert["status"] == "safe" and cert["obligations"] == 3 and
                    evidence["outcome"] == "complete" and
                    claim["result"] == dict(kind="closure", entries=3), "uncertified closure")
        else:
            require(len(report["trace"]) == 5 and report["outcome"]["name"] == "State::no_lost_update",
                    "wrong replay")
            require(cert["status"] == "violation" and cert["key"] == key and
                    evidence["outcome"] == "failure" and
                    claim["result"] == dict(kind="invariant", name=key["name"], occurrence=0,
                                           slot=0, traceStates=5), "uncertified named replay")
        print(f"{model}: engine {code}, {verdict}, strict {strict}, "
              f"installed wall {elapsed:.3f}s, receipt {claim['input']}", flush=True)
    require(len(runs) == 2 and None not in runs, "missing or repeated invocation")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        captures(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        readiness(Path(sys.argv[1]))
