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


def invoke(directory: Path, model: str, source: Path | None = None) -> dict:
    args = [directory / "spock", "check", "--experimental-certified-run",
            "--experimental-require-certification", source or MODELS[model][0], "--model", model]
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


def require_withheld(model: str, result: dict) -> None:
    decision = result.get("order", {})
    require(result["exit"] == 15 and result["verdict"] == "incomplete"
            and result["evidence"] is None and "claim" not in result
            and decision["status"] == "unsupported"
            and decision["reason"] == "nested_action_continuation"
            and "unsupported" in result["error"], f"{model}: expected #608 refusal")


def readiness(directory: Path, reports: Path | None = None, repeat: bool = False,
              *, integrated: bool = False) -> None:
    order = runpy.run_path(str(Path(__file__).with_name("rust_search_order.py")))
    cases = MODELS.copy()
    if integrated:
        fixtures = order["FIXTURES"]
        cases.update(b0_safe=(fixtures / "b0_safe.spock", 0, 2, ""),
                     b0_bad=(fixtures / "b0_bad.spock", 12, 2, "Lamps::daylight"),
                     continuation_free=(fixtures / "continuation_free.spock", 0, 2, ""))
    models = ("three_rms",) if repeat else tuple(cases)
    runs = set()
    packets = set()
    seal = sha256((directory / "checker/manifest.json").read_bytes()).hexdigest()
    for model in models:
        source, code, entries, invariant = cases[model]
        ordinary, program = order["execute"](directory / "spock", source, model, code)
        start = monotonic()
        result = invoke(directory, model, source)
        elapsed = monotonic() - start
        engine = result["engine"]
        require(engine and engine["exit"] == code and engine["report"]["model"] == model
                and result["files"] == [source.name] and order["stable"](engine["report"]) == ordinary,
                f"{model}: engine differs from ordinary execution")
        runs.add(result["invocation"])
        decision = result["order"]
        packet = decision["packet_sha256"]
        require(decision["ir_sha256"] == sha256(CASES["encode"](program)).hexdigest()
                and len(bytes.fromhex(packet)) == 32, f"{model}: wrong IR or packet identity")
        packets.add(packet)
        if integrated and (model == "halt" or model not in MODELS):
            check_issuer(result, model, packet, seal, code, entries, invariant)
        if model == "halt":
            require(decision["status"] == "eligible" and packet == result["claim"]["input"],
                    "issued claim does not bind the eligible packet")
            check_deadlock(result, source, invariant, seal, integrated)
        elif model in MODELS:
            require_withheld(model, result)
            if code == 0:
                require(ordinary["outcome"]["kind"] == "ok" and ordinary["distinct"] == entries,
                        f"{model}: wrong cover")
            else:
                require(ordinary["outcome"] == dict(kind="invariant", name=invariant)
                        and len(ordinary["trace"]) == 5, f"{model}: wrong invariant replay")
        if reports is not None:
            if repeat:
                prior = CASES["parse"]((reports / "three_rms.json").read_bytes())
                require(prior["invocation"] != result["invocation"]
                        and prior["order"]["packet_sha256"] != packet
                        and prior["order"]["ir_sha256"] == decision["ir_sha256"]
                        and prior["exit"] == 15 and "claim" not in prior,
                        "expected a fresh unsupported transaction search")
            path = reports / (model + (".repeat.json" if repeat else ".json"))
            with path.open("x") as output:
                json.dump(result, output)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"{model}: engine {code}, {result['verdict']}, strict {result['exit']}, "
              f"installed wall {elapsed:.3f}s, child peak so far "
              f"{peak * (1 if sys.platform == 'darwin' else 1024)} bytes, "
              f"run {result['invocation']}, packet {packet}", flush=True)
    require(len(runs) == len(packets) == len(models) and None not in runs,
            "missing or repeated invocation or packet")


def check_issuer(result: dict, model: str, packet: str, seal: str, code: int,
                 entries: int, invariant: str) -> None:
    contract = {"halt": "vrai.deadlock/1", "mc": "vrai.recording/1",
                "three_rms": "vrai.recording/1", "continuation_free": "vrai.recording/1"}.get(
        model, "vrai.b0-source/1")
    require(result["exit"] == int(code != 0) and result["order"]["status"] == "eligible",
            f"{model}: issuance failed: {result.get('error')}")
    claim, evidence = result["claim"], result["evidence"]
    identity, cert = evidence["identity"], evidence["certification"]
    require(claim["schema"] == "vrai.rust-search-claim/3" and claim["contract"] == contract
            and identity["certification"]["strategy"] == contract
            and identity["tools"]["checker"] == seal and claim["model"] == model
            and identity["invocation"] == claim["run"] == result["invocation"]
            and cert["receipt"] == claim["input"] == packet, f"{model}: issuer or binding mismatch")
    if code == 0:
        require(cert["status"] == "safe" and cert["obligations"] == entries
                and result["engine"]["report"]["distinct"] == entries
                and claim["result"] == dict(kind="closure", entries=entries), "wrong cover")
    elif code == 12:
        keys = [row["key"] for row in evidence["claims"]]
        require([key["name"] for key in keys] == ["Lamps::exclusive"] * 2 + [invariant]
                and cert["status"] == "violation" and cert["key"] == keys[2]
                and claim["result"] == dict(kind="invariant", name=invariant, occurrence=2,
                                           slot=2, traceStates=entries), "wrong replay")


def check_deadlock(result: dict, source: Path, invariant: str, seal: str,
                   integrated: bool = False) -> None:
    model, code = "halt", 11
    require(result["exit"] == 1 and result["verdict"] == "certified_violation"
            and result["error"] is None, "expected installed mandatory violation")
    report = result["engine"]["report"]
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
    require(claim["schema"] == f"vrai.rust-search-claim/{3 if integrated else 2}" and
            evidence["schema"] == "vrai.evidence-report/2" and
            identity["tools"]["checker"] == seal and
            identity["model"]["entry"] == source.name and
            identity["model"]["binding"]["model"] == claim["model"] == model and
            identity["invocation"] == claim["run"] == result["invocation"] and
            evidence["raw"] == dict(exit=code, cached=False) and
            cert["scope"] == "source_model" and cert["receipt"] == claim["input"],
            f"{model}: engine, source claim or receipt mismatch")
    mandatory = evidence["mandatory"]
    expected = ["initialization", "type_checks", "deadlock"]
    require([row["obligation"] for row in mandatory] == expected, "wrong mandatory inventory")
    key, = [row["key"] for row in evidence["claims"]]
    require(key["model"] == identity["model"] and key["occurrence"] == 0 and
            key["name"] == invariant, "wrong source request")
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


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[2] in ("--reports", "--repeat"):
        readiness(Path(sys.argv[1]), Path(sys.argv[3]), sys.argv[2] == "--repeat")
    elif sys.argv[2:] == ["--source"]:
        readiness(Path(sys.argv[1]), integrated=True)
    elif sys.argv[2:] == ["--bound"]:
        order = runpy.run_path(str(Path(__file__).with_name("rust_search_order.py")))
        for model in ("one_proc", "two_procs", "mc", "three_rms"):
            source, code, _, _ = MODELS[model]
            order["check"](Path(sys.argv[1]) / "spock", source, model, code, False)
    elif sys.argv[2:] == ["--damage"]:
        damaged(Path(sys.argv[1]))
        substitutions(Path(sys.argv[1]))
    elif len(sys.argv) == 3:
        captures(Path(sys.argv[1]), Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        readiness(Path(sys.argv[1]))
    else:
        sys.exit("expected installation and optional captures or --reports/--repeat directory")
