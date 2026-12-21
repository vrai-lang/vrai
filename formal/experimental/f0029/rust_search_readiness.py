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
MODELS = CASES["MODELS"]
VERSIONED = {**MODELS, "continuation_free": (
    CASES["SINGLETON"].with_name("continuation_free.spock"), 0, 2, "Toggle::consistent")}
require = CASES["require"]
HEADER = "front/family/ParametricInput.lean"
HEADER_ATTACKS = ("header", "resealed header")


def invoke(directory: Path, model: str) -> dict:
    args = [directory / "spock", "check", "--experimental-certified-run",
            "--experimental-require-certification", VERSIONED[model][0], "--model", model]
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
    source = directory / "checker/front/source"
    isolated = () if not source.is_dir() else (
        "front/source/plan.json", "front/source/B0V1Select.lean", "front/source/B0V1Kernel.lean",
        "front/source/RustSearchVerify.lean", "front/source/B0V1Audit.lean",
        "front/record/plan.json", "front/record/RustSearchVerify.lean",
        "front/record/RustRecordingEstablished.lean", "front/record/RustSearchProjection.lean",
        "modules/B0V1Route.olean",
        "modules/B0V1Inventory.olean", "modules/B0V1Translation.olean", "modules/B0V1Packet.olean",
        "modules/B0V1Statement.olean", "modules/B0V1Plain.olean", "modules/B0V1Source.olean",
    )
    for leaf in (*isolated, "modules/Pipeline/Lowering/Check.olean", "modules/SemOutcome.olean",
                 "modules/CertifiedRun/Order.olean", "modules/CertifiedRun/Transport.olean",
                 "modules/RustSearchInputs.olean", "modules/RustSearchValidation.olean",
                 "modules/RustSearchQuotation.olean", "modules/RustSearchChunks.olean", "modules/B0Complete.olean",
                 "front/b0/plan.json", "front/b0/RustB0Established.lean", "front/b0/RustSearchVerify.lean",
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
    runs = {CASES["compare"](directory, scratch, model) for model in MODELS}
    require(len(runs) == len(MODELS), "reused nonce")
    damaged(directory)
    substitutions(directory)


def readiness(directory: Path, reports: Path | None = None, repeat: bool = False,
              *, versioned: bool = False) -> None:
    order = runpy.run_path(str(Path(__file__).with_name("rust_search_order.py")))
    require((directory / "checker/front/source/plan.json").is_file() == versioned,
            "wrong installation profile")
    models = ("three_rms",) if repeat else tuple(VERSIONED if versioned else MODELS)
    runs = set()
    receipts = set()
    seal = sha256((directory / "checker/manifest.json").read_bytes()).hexdigest()
    for model in models:
        source, code, entries, invariant = VERSIONED[model]
        start = monotonic()
        result = invoke(directory, model)
        elapsed = monotonic() - start
        engine = result["engine"]
        require(engine and engine["exit"] == code and engine["report"]["model"] == model
                and result["files"] == [source.name], f"lost engine tier: {result}")
        runs.add(result["invocation"])
        report = engine["report"]
        ordinary, program = order["execute"](directory / "spock", source, model, code)
        require(order["stable"](report) == ordinary, f"{model}: engine observation changed")
        require("order" in result, f"{model}: missing order decision: {result.get('error')}")
        observed = result["order"]
        digest = sha256(json.dumps(program, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        packet = observed["packet_sha256"]
        require(observed["ir_sha256"] == digest and len(bytes.fromhex(packet)) == 32,
                f"{model}: wrong IR or packet digest")
        receipts.add(packet)
        if reports is not None:
            if repeat:
                prior = CASES["parse"]((reports / "three_rms.json").read_bytes())
                require(prior["invocation"] != result["invocation"] and
                        prior["order"]["packet_sha256"] != packet and
                        prior["order"]["ir_sha256"] == digest,
                        "expected a fresh search of the same transaction IR")
            path = reports / (model + (".repeat.json" if repeat else ".json"))
            with path.open("x") as output:
                json.dump(result, output)
        if model not in ("b0_safe", "b0_bad", "continuation_free"):
            require(result["exit"] == 15 and result["verdict"] == "incomplete"
                    and result["evidence"] is None and "claim" not in result
                    and observed["status"] == "unsupported" and "unsupported" in result["error"]
                    and observed["reason"] == "nested_action_continuation",
                    f"{model}: expected continuation refusal, got {result}")
            if code == 0:
                require(report["distinct"] == entries and report["outcome"]["kind"] == "ok",
                        f"{model}: wrong withheld cover")
            else:
                require(len(report["trace"]) == entries and report["outcome"]["name"] == invariant,
                        f"{model}: wrong withheld replay")
            print(f"{model}: engine {code}, unsupported, strict 15, run {result['invocation']}, "
                  f"packet {packet}", flush=True)
            continue
        strict, verdict = (0, "certified") if code == 0 else (1, "certified_violation")
        require(result["exit"] == strict and result["verdict"] == verdict and result["error"] is None,
                f"{model}: expected {verdict}, got {result.get('error') or result}")
        claim = result["claim"]
        require(observed["status"] == "eligible" and claim["input"] == packet,
                f"{model}: claim does not identify eligible packet")
        evidence = result["evidence"]
        identity = evidence["identity"]
        if versioned:
            expected_contract = ("vrai.recording/1" if model == "continuation_free"
                                 else "vrai.b0-source/1")
            require(claim["schema"] == "vrai.rust-search-claim/2" and
                    claim["contract"] == identity["certification"]["strategy"] == expected_contract,
                    f"{model}: missing or wrong source contract")
        else:
            require(claim["schema"] == "vrai.rust-search-claim/1" and "contract" not in claim,
                    f"{model}: legacy profile changed")
        assumptions = identity["certification"]["assumptions"]
        require(isinstance(assumptions, list), f"{model}: missing declared assumptions")
        require("Lean compiled rustCapture% reading rust-run.json via Json.parse, decode and ToExpr"
                in assumptions, f"{model}: missing compiled input quotation assumption")
        require("Lean compiled #eval rendering of F0029.RustSearch.response into verified.json"
                in assumptions, f"{model}: missing compiled rendering assumption")
        cert = evidence["certification"]
        require(evidence["schema"] == "vrai.evidence-report/1" and
                identity["tools"]["checker"] == seal and
                identity["model"]["entry"] == source.name and
                identity["model"]["binding"]["model"] == claim["model"] == model and
                identity["invocation"] == claim["run"] == result["invocation"] and
                evidence["raw"] == dict(exit=code, cached=False) and
                cert["scope"] == "source_model" and cert["receipt"] == claim["input"],
                f"{model}: engine, source claim or receipt mismatch")
        expected = {
            "b0_safe": ["Lamps::exclusive", "Lamps::exclusive"],
            "b0_bad": ["Lamps::exclusive", "Lamps::exclusive", "Lamps::daylight"],
        }.get(model, [invariant])
        keys = [row["key"] for row in evidence["claims"]]
        require([key["name"] for key in keys] == expected, "wrong source request order")
        for i, key in enumerate(keys):
            require(key["model"] == identity["model"] and key["occurrence"] == i and
                    key["origin"]["setting"]["position"] == i, "wrong source occurrence")
        if code == 0:
            require(report["distinct"] == entries and report["outcome"]["kind"] == "ok",
                    "wrong closure")
            require(cert["status"] == "safe" and cert["obligations"] == entries and
                    evidence["outcome"] == "complete" and
                    claim["result"] == dict(kind="closure", entries=entries), "uncertified closure")
        else:
            require(len(report["trace"]) == entries and report["outcome"]["name"] == invariant,
                    "wrong replay")
            occurrence = expected.index(invariant)
            key = keys[occurrence]
            require(cert["status"] == "violation" and cert["key"] == key and
                    evidence["outcome"] == "failure" and
                    claim["result"] == dict(kind="invariant", name=key["name"], occurrence=occurrence,
                                           slot=occurrence, traceStates=entries), "uncertified named replay")
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"{model}: engine {code}, {verdict}, strict {strict}, "
              f"installed wall {elapsed:.3f}s, child peak so far "
              f"{peak * (1 if sys.platform == 'darwin' else 1024)} bytes, "
              f"run {claim['run']}, receipt {claim['input']}", flush=True)
    require(len(runs) == len(receipts) == len(models) and None not in runs,
            "missing or repeated invocation or receipt")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[2] in ("--reports", "--source-reports", "--repeat"):
        readiness(Path(sys.argv[1]), Path(sys.argv[3]), sys.argv[2] == "--repeat",
                  versioned=sys.argv[2] == "--source-reports")
    elif sys.argv[2:] == ["--damage"]:
        damaged(Path(sys.argv[1]))
        substitutions(Path(sys.argv[1]))
    elif len(sys.argv) == 3:
        captures(Path(sys.argv[1]), Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        readiness(Path(sys.argv[1]))
    else:
        sys.exit("expected installation and optional captures or --reports/--repeat directory")
