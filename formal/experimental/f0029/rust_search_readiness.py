"""#585. Check the installed source verdict against each observed engine result."""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

CASES = runpy.run_path(str(Path(__file__).with_name("rust_capture_cases.py")))
SOURCE = CASES["SOURCE"]
require = CASES["require"]
HEADER = "front/family/ParametricInput.lean"
HEADER_ATTACKS = ("header", "resealed header")
MODELS = {
    "three_rms": (SOURCE.with_name("tcommit.spock"), 0, 34, "State::consistent"),
    "halt": (Path(__file__).resolve().parent.parent / "deadlock/halt.spock", 11, 0, "State::bounded"),
    "mc": (SOURCE.with_name("two_phase_handshake.spock"), 0, 4, "State::inv"),
    "one_proc": (SOURCE, 0, 3, "State::no_lost_update"),
    "two_procs": (SOURCE, 12, 0, "State::no_lost_update"),
}


def invoke(directory: Path, model: str) -> dict:
    args = [directory / "spock", "check", "--experimental-certified-run",
            "--experimental-require-certification", MODELS[model][0], "--model", model]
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
    for leaf in ("front/scalar/plan.json", "front/scalar/RustScalarFront.lean",
                 "front/scalar/RustScalarAlign.lean", "front/scalar/RustScalarEstablished.lean",
                 "front/scalar/RustSearchVerify.lean", "modules/Pipeline/Lowering/Check.olean", "modules/SemOutcome.olean",
                 "modules/RustSearchChunks.olean",
                 "front/family/plan.json", "front/family/RustSearchVerify.lean",
                 "front/family/RustFamilyEstablished.lean", "modules/FamilyFrontRun.olean",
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
    leaf = HEADER if attack in HEADER_ATTACKS else "RustSearchVerify.lean"
    target = checker / leaf
    if attack == "removed replay pin":
        manifest = checker / "manifest.json"
        data = CASES["parse"](manifest.read_bytes())
        del data["deadlock_replay"]
        manifest.unlink()
        manifest.write_text(json.dumps(data, sort_keys=True))
        seal = copy / "seal"
        seal.unlink()
        seal.write_text(sha256(manifest.read_bytes()).hexdigest() + "\n")
        return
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
    if leaf == HEADER:
        # A semantically inert edit still invalidates the reviewed bytes.
        target.write_bytes((original / "checker" / leaf).read_bytes() + b"\n")
    else:
        require(attack in ("imports only", "resealed imports only"), "unknown control")
        target.write_bytes(b"import RustSearchQuote\n")
    if attack in ("resealed imports only", "resealed header"):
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
              ("checker/RustSearchVerify.lean", "checker/" + HEADER, "checker/manifest.json", "seal")}
    for attack, diagnostic in [
        ("removed replay pin", "checker manifest differs from installed CLI"),
        ("header", f"checker input changed: {HEADER}"),
        ("resealed header", "checker manifest differs from installed CLI"),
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
            result = failed(copy, "three_rms" if attack in HEADER_ATTACKS else "two_procs")
            require(result["engine"] is None and diagnostic in result["error"],
                    f"{attack}: unexpected refusal {result}")
            print(f"rejected {attack} before search")


def captures(directory: Path, scratch: Path) -> None:
    runs = {CASES["compare"](directory, scratch, model, code, source, entries)
            for model, (source, code, entries, _) in MODELS.items()}
    require(len(runs) == len(MODELS), "reused nonce")
    damaged(directory)
    substitutions(directory)


def readiness(directory: Path, reports: Path | None = None, repeat: bool = False) -> None:
    models = ("three_rms",) if repeat else tuple(MODELS)
    runs = set()
    receipts = set()
    seal = sha256((directory / "checker/manifest.json").read_bytes()).hexdigest()
    for model in models:
        source, code, entries, invariant = MODELS[model]
        start = monotonic()
        result = invoke(directory, model)
        elapsed = monotonic() - start
        strict, verdict = (0, "certified") if code == 0 else (1, "certified_violation")
        require(result["exit"] == strict and result["verdict"] == verdict and result["error"] is None,
                f"{model}: expected {verdict}, got {result.get('error') or result}")
        engine = result["engine"]
        require(engine and engine["exit"] == code and engine["report"]["model"] == model
                and result["files"] == [source.name], f"lost engine tier: {result}")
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
        version = 2 if code == 11 else 1
        require(claim["schema"] == f"vrai.rust-search-claim/{version}" and
                evidence["schema"] == f"vrai.evidence-report/{version}" and
                identity["tools"]["checker"] == seal and
                identity["model"]["entry"] == source.name and
                identity["model"]["binding"]["model"] == claim["model"] == model and
                identity["invocation"] == claim["run"] == result["invocation"] and
                evidence["raw"] == dict(exit=code, cached=False) and
                cert["scope"] == "source_model" and cert["receipt"] == claim["input"],
                f"{model}: engine, source claim or receipt mismatch")
        mandatory = evidence["mandatory"]
        expected = ["initialization", "type_checks"] + (["deadlock"] if model in ("mc", "halt") else [])
        require([row["obligation"] for row in mandatory] == expected, "wrong mandatory inventory")
        if code == 0:
            require(all(row["certified"] == row["engine"] == {"status": "established"}
                        for row in mandatory), "mandatory checks not established")
        key, = [row["key"] for row in evidence["claims"]]
        require(key["model"] == identity["model"] and key["occurrence"] == 0 and
                key["name"] == invariant, "wrong source request")
        receipts.add(claim["input"])
        if code == 0:
            require(report["distinct"] == entries and report["outcome"]["kind"] == "ok",
                    "wrong closure")
            require(cert["status"] == "safe" and cert["obligations"] == entries and
                    evidence["outcome"] == "complete" and
                    claim["result"] == dict(kind="closure", entries=entries), "uncertified closure")
        elif code == 11:
            require(report["outcome"]["kind"] == "deadlock" and
                    [step["state"] for step in report["trace"]] == [{"x": i} for i in range(3)] and
                    claim["result"] == dict(kind="deadlock", traceStates=3), "wrong blocked path")
            rows = [{"Struct": [0, [{"Int": i}]]} for i in range(3)]
            trace = sha256(CASES["encode"](rows)).hexdigest()
            stopped = dict(status="unchecked", why=dict(reason="stopped_at_failure"))
            require(cert == dict(status="mandatory_violation", scope="source_model",
                                 origin=identity["model"], obligation="deadlock",
                                 receipt=claim["input"], trace=trace)
                    and evidence["outcome"] == "failure" and evidence["certified_claims"] == 0
                    and evidence["claims"][0]["certified"] == stopped
                    and all(row["certified"] == stopped for row in mandatory[:2])
                    and mandatory[2]["engine_reported"] == dict(
                        status="unknown", why=dict(reason="unvalidated_deadlock", trace=trace))
                    and mandatory[2]["certified"] == mandatory[2]["engine"] == dict(status="refuted"),
                    "wrong mandatory replay or unrelated checks promoted")
        else:
            require(len(report["trace"]) == 5 and report["outcome"]["name"] == "State::no_lost_update",
                    "wrong replay")
            require(cert["status"] == "violation" and cert["key"] == key and
                    evidence["outcome"] == "failure" and
                    claim["result"] == dict(kind="invariant", name=key["name"], occurrence=0,
                                           slot=0, traceStates=5), "uncertified named replay")
        if reports is not None:
            if repeat:
                prior = CASES["parse"]((reports / "three_rms.json").read_bytes())
                require(prior["claim"]["run"] != claim["run"] and
                        prior["claim"]["input"] != claim["input"] and
                        prior["evidence"]["identity"]["tools"]["checker"] == seal,
                        "expected a fresh search on the same installation")
            path = reports / (model + (".repeat.json" if repeat else ".json"))
            with path.open("x") as output:
                json.dump(result, output)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"{model}: engine {code}, {verdict}, strict {strict}, "
              f"installed wall {elapsed:.3f}s, child peak so far "
              f"{peak * (1 if sys.platform == 'darwin' else 1024)} bytes, "
              f"run {claim['run']}, receipt {claim['input']}", flush=True)
    require(len(runs) == len(receipts) == len(models) and None not in runs,
            "missing or repeated invocation or receipt")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[2] in ("--reports", "--repeat"):
        readiness(Path(sys.argv[1]), Path(sys.argv[3]), sys.argv[2] == "--repeat")
    elif len(sys.argv) == 3:
        captures(Path(sys.argv[1]), Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        readiness(Path(sys.argv[1]))
    else:
        sys.exit("expected installation and optional captures or --reports/--repeat directory")
