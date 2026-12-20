"""#585. Check the installed source verdict against each observed engine result."""
from __future__ import annotations

import errno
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

HERE = Path(__file__).resolve().parent
CASES = runpy.run_path(str(HERE / "rust_capture_cases.py"))
SOURCE = CASES["SOURCE"]
require = CASES["require"]
HEADER = "front/family/ParametricInput.lean"
HEADER_ATTACKS = ("header", "resealed header")
MODELS = {
    "three_rms": (SOURCE.with_name("tcommit.spock"), 0, 34, "State::consistent"),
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


def failed(directory: Path, model: str, source: Path | None = None) -> dict:
    obj = invoke(directory, model, source)
    require(obj["exit"] == 150 and obj["verdict"] == "evidence_failure"
            and obj["evidence"] is None and "claim" not in obj,
            f"{model}: expected evidence failure, got {obj}")
    return obj


def intact(directory: Path) -> None:
    # Frozen::new checks the embedded CLI seal and every manifest member
    # before Inputs::load checks scope. Stop there, before search or Python.
    model = "three_rms"
    source = MODELS[model][0]
    body = source.read_bytes()
    require(body.count(b"deadlock = false;") == 1, "expected explicit tcommit setting")
    with TemporaryDirectory() as tmp:
        probe = Path(tmp).resolve() / source.name
        probe.write_bytes(body.replace(b"deadlock = false;", b"deadlock = true;"))
        result = failed(directory, model, probe)
    require(result["engine"] is None and result["invocation"] is None and
            result["error"] == "outside the explicit invariant capture slice",
            f"CLI did not pass installation validation: {result['error']}")
    print("intact CLI seal: reached the deadlock scope check before search")


def missing(directory: Path, leaf: str, model: str) -> None:
    # Unlink only the test copy, never write through a shared inode.
    with TemporaryDirectory(dir=directory.parent) as root:
        copy = Path(root) / "install"
        shutil.copytree(directory, copy, copy_function=os.link)
        (copy / "checker" / leaf).unlink()
        result = failed(copy, model)
        require(result["engine"] is None and result["invocation"] is None and
                result["error"].endswith(f"(os error {errno.ENOENT})"),
                f"expected missing file {leaf}, got {result}")
        if leaf.startswith("bundle/"):
            # Even on a key miss, damage cannot route to a fresh proof.
            try:
                staging(copy / "checker", b"{}", model, False)
            except ValueError as error:
                require(str(error) == "missing family input " + leaf.removeprefix("bundle/"),
                        f"unexpected staging error {error}")
            else:
                raise ValueError(f"fell back on damaged bundle {leaf}")
        print(f"rejected missing {leaf} before search")


def staging(checker: Path, graph: bytes, model: str, hit: bool) -> None:
    """Inspect the private work directory before the first frontend proof."""
    check = runpy.run_path(str(checker / "rust_search_check.py"))
    names = check["plan_for"](True)["bundle"]
    expected = set(names) if hit else set()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "surface.json").write_bytes(graph)
        (work / "selection").write_bytes(model.encode())
        require(check["stage_family"](work, names) == expected, "wrong family route")
        require({f.name for f in work.iterdir()} ==
                {"surface.json", "selection", *(n + ".olean" for n in expected)},
                "unexpected files staged for production")
        for name in expected:
            obj = name + ".olean"
            src = checker / "bundle/modules" / obj
            require((work / obj).read_bytes() == src.read_bytes() and
                    not (work / obj).samefile(src), f"expected private copy of {obj}")


def bundle_controls(directory: Path) -> None:
    intact(directory)
    checker = directory / "checker"
    root = checker / "bundle"
    model = "three_rms"
    stage = runpy.run_path(str(HERE / "rust_search_stage.py"))
    builder = runpy.run_path(str(HERE / "rust_family_bundle.py"))
    plan = CASES["parse"]((checker / "front/family/plan.json").read_bytes())
    edges = {**CASES["parse"]((checker / "edges.json").read_bytes()),
             **plan["shared"], **plan["local"]}
    imports = builder["closure"]({k: set(v) for k, v in edges.items()})
    names = [n for n in plan["local"] if n in imports]
    require(names == plan["bundle"] and len(names) == 32, "wrong family proof inventory")
    require(CASES["parse"]((root / "imports.json").read_bytes()) ==
            {k: sorted(v) for k, v in imports.items()}, "wrong family imports")
    exporter = directory / "surface_ast_dump"
    require((root / "exporter.sha256").read_text().strip() == stage["digest"](exporter) and
            (checker / "sources.sha256").read_text().strip() == stage["PIN"],
            "wrong family build inputs")
    graph = builder["export"](exporter, MODELS[model][0], model)
    require((root / "surface.json").read_bytes() == graph and
            (root / "selection").read_bytes() == model.encode(), "incorrect bundle key")
    manifest = checker / "manifest.json"
    require(stage["digest"](manifest) == (directory / "seal").read_text().strip(),
            "unsealed checker")
    hashes = CASES["parse"](manifest.read_bytes())["hashes"]
    leaves = {"surface.json", "selection", "imports.json", "exporter.sha256",
              *("modules/" + name + ".olean" for name in names)}
    require({k for k in hashes if k.startswith("bundle/")} == {"bundle/" + k for k in leaves}
            and all(stage["digest"](root / k) == hashes["bundle/" + k] for k in leaves),
            "unsealed family artifact")
    print(f"family seal: {model}, {len(names)} objects, {len(imports)} project modules")
    staging(checker, graph, model, True)
    staging(checker, graph, "one_proc", False)
    changed = CASES["parse"](graph)
    entry, = changed["inventory"]
    require(entry["model"] == model and entry["invariant"] == [MODELS[model][3]],
            "wrong inventory control input")
    entry["invariant"] = []
    staging(checker, json.dumps(changed, sort_keys=True, separators=(",", ":"),
                                ensure_ascii=False).encode(), model, False)
    print("family staging: matched exact graph, missed changed selection and inventory")
    for leaf in ("surface.json", "selection", "imports.json", "modules/FamilyAcceptedFull.olean"):
        missing(directory, "bundle/" + leaf, model)
    bundle_substitutions(directory)


def reseal(copy: Path, leaf: str) -> None:
    manifest = copy / "checker/manifest.json"
    data = CASES["parse"](manifest.read_bytes())
    data["hashes"][leaf] = sha256((copy / "checker" / leaf).read_bytes()).hexdigest()
    manifest.unlink()
    manifest.write_text(json.dumps(data, sort_keys=True))
    seal = copy / "seal"
    seal.unlink()
    seal.write_text(sha256(manifest.read_bytes()).hexdigest() + "\n")


def bundle_substitutions(directory: Path) -> None:
    checker = directory / "checker"
    graph = CASES["parse"]((checker / "bundle/surface.json").read_bytes())
    graph["inventory"][0]["invariant"] = []
    changes = {
        "bundle/surface.json": CASES["encode"](graph),
        "bundle/selection": b"one_proc",
        "rust_search_check.py": (checker / "rust_search_check.py").read_bytes() + b"\n",
        "sources.sha256": b"0" * 64 + b"\n",
        "bundle/modules/FamilyAcceptedFull.olean":
            (checker / "bundle/modules/FamilyFullTr.olean").read_bytes(),
        "modules/Surface/Check/Expr.olean": (checker / "modules/SemOutcome.olean").read_bytes(),
    }
    for leaf, replacement in changes.items():
        original = (checker / leaf).read_bytes()
        require(original != replacement, f"vacuous substitution of {leaf}")
        for forged in (False, True):
            with TemporaryDirectory(dir=directory.parent) as tmp:
                copy = Path(tmp) / "install"
                shutil.copytree(directory, copy, copy_function=os.link)
                target = copy / "checker" / leaf
                target.unlink()
                target.write_bytes(replacement)
                if forged:
                    reseal(copy, leaf)
                expected = ("checker manifest differs from installed CLI" if forged else
                            f"checker input changed: {leaf}")
                result = failed(copy, "three_rms")
                require(result["engine"] is None and expected in result["error"],
                        f"{leaf}: unexpected refusal {result}")
                require((checker / leaf).read_bytes() == original, "original input changed")
                print(f"rejected {'resealed' if forged else 'substituted'} {leaf} before search")


def damaged(directory: Path) -> None:
    for leaf in ("modules/Pipeline/Lowering/Check.olean", "modules/SemOutcome.olean",
                 "modules/RustSearchChunks.olean",
                 "front/family/plan.json", "front/family/RustSearchVerify.lean",
                 "front/family/RustFamilyEstablished.lean", "modules/FamilyFrontRun.olean",
                 "front/InstanceRustReaders.lean", "modules/FamilyLookups.olean", "front.json",
                 "front/InstanceRustInputs.lean", "front/InstanceRustParts.lean",
                 "front/InstanceRustProduction.lean", "front/InstanceRustInventory.lean",
                 "RustSearchKernel.lean", "RustSearchVerify.lean", "rust_search_check.py",
                 "sources.sha256", "manifest.json"):
        missing(directory, leaf, "one_proc")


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
        reseal(copy, leaf)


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
    runs = {CASES["compare"](directory, scratch, model, code, source, entries)
            for model, (source, code, entries, _) in MODELS.items()}
    require(len(runs) == len(MODELS), "reused nonce")
    damaged(directory)
    substitutions(directory)


def readiness(directory: Path, reports: Path | None = None, mode: str = "--reports",
              shifted: Path | None = None) -> None:
    models = tuple(MODELS) if mode == "--reports" and not shifted else ("three_rms",)
    repeat = mode == "--repeat"
    runs = set()
    receipts = set()
    seal = sha256((directory / "checker/manifest.json").read_bytes()).hexdigest()
    for model in models:
        source, code, entries, invariant = MODELS[model]
        start = monotonic()
        result = invoke(directory, model, shifted)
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
        require(claim["schema"] == "vrai.rust-search-claim/1" and
                evidence["schema"] == "vrai.evidence-report/1" and
                identity["tools"]["checker"] == seal and
                identity["model"]["entry"] == source.name and
                identity["model"]["binding"]["model"] == claim["model"] == model and
                identity["invocation"] == claim["run"] == result["invocation"] and
                evidence["raw"] == dict(exit=code, cached=False) and
                cert["scope"] == "source_model" and cert["receipt"] == claim["input"],
                f"{model}: engine, source claim or receipt mismatch")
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
        else:
            require(len(report["trace"]) == 5 and report["outcome"]["name"] == "State::no_lost_update",
                    "wrong replay")
            require(cert["status"] == "violation" and cert["key"] == key and
                    evidence["outcome"] == "failure" and
                    claim["result"] == dict(kind="invariant", name=key["name"], occurrence=0,
                                           slot=0, traceStates=5), "uncertified named replay")
        if reports is not None:
            if repeat or shifted:
                prior = CASES["parse"]((reports / "three_rms.json").read_bytes())
                require(prior["claim"]["run"] != claim["run"] and
                        prior["claim"]["input"] != claim["input"] and
                        prior["evidence"]["identity"]["tools"]["checker"] == seal,
                        "expected a fresh search on the same installation")
                if shifted:
                    old, = prior["evidence"]["claims"]
                    prior_key = old["key"]
                    site = prior_key["origin"]["setting"]["site"]
                    site["lo"] += 1
                    site["hi"] += 1
                    require(key == prior_key, "receipt did not bind shifted request")
            suffix = ".shifted" if shifted else ".repeat" if repeat else ""
            path = reports / (model + suffix + ".json")
            with path.open("x") as output:
                json.dump(result, output)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"{model}: engine {code}, {verdict}, strict {strict}, "
              f"installed wall {elapsed:.3f}s, child peak so far "
              f"{peak * (1 if sys.platform == 'darwin' else 1024)} bytes, "
              f"run {claim['run']}, receipt {claim['input']}", flush=True)
    require(len(runs) == len(receipts) == len(models) and None not in runs,
            "missing or repeated invocation or receipt")


def shifted_model(directory: Path, reports: Path) -> None:
    intact(directory)
    model = "three_rms"
    source = MODELS[model][0]
    checker = directory / "checker"
    export = runpy.run_path(str(HERE / "rust_family_bundle.py"))["export"]
    with TemporaryDirectory(dir=reports) as tmp:
        shifted = Path(tmp).resolve() / source.name
        shifted.write_bytes(b"\n" + source.read_bytes())
        graph = export((directory / "surface_ast_dump").resolve(), shifted, model)
        require(graph != (checker / "bundle/surface.json").read_bytes(), "expected changed graph")
        staging(checker, graph, model, False)
        readiness(directory, reports, shifted=shifted)
        print("shifted spans: fresh production proof, 34 states, shifted request")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[2] == "--bundle":
        bundle_controls(Path(sys.argv[1]))
    elif len(sys.argv) == 4 and sys.argv[2] == "--shifted":
        shifted_model(Path(sys.argv[1]), Path(sys.argv[3]))
    elif len(sys.argv) == 4 and sys.argv[2] in ("--reports", "--first", "--repeat"):
        readiness(Path(sys.argv[1]), Path(sys.argv[3]), sys.argv[2])
    elif len(sys.argv) == 3:
        captures(Path(sys.argv[1]), Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        readiness(Path(sys.argv[1]))
    else:
        sys.exit("expected installation and optional captures or --reports/--first/--repeat/--shifted directory")
