"""Independently recompute M8 template maps and test the #587 substitution."""

from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver import LEAN, encode, require
from portable.package import PILOT, sources
from production import FAMILIES, Family

# Historical fingerprints only. The driver never imports this test.
BASE = "545d60136db4ae4e35b7e98258b3ac206b9b99ab"
REVISION = "f1313cc98c10c8ae6ce03a5e016da3395ca135fa"
M8 = {
    "publish.spock": "99f1bb2779a4efe106d31ab433b62e2ffd80635a552d42d77ee206fad7315bf1",
    "tcommit.spock": "26c22a84a50a1bc73f04f7e6276626ae9003883c94f84107f90ef4fc0f55f402",
    "bounded_publish.spock": "af30bcffc394ace9a9c90f9305f3fe385d3634303e5ab1a11b9fc4897b3b0c29",
}
CANDIDATE = {
    "publish.spock": "7ea5974ff7f75a78304c169f8180cb9cba3e6d16af47b873bc701d50b974cf81",
    "tcommit.spock": "4f4df8537cebf4326d31e6c8d8920a017e74276f2cf1fe856b423d566de55fbc",
    "bounded_publish.spock": "77f82ab9b949d33bb81d2c7b4c9b6ebcfc39122634f22a739812c54d01792bc7",
}


def fingerprint(files: dict[str, str]) -> str:
    return sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def reject(family: Family, directory: Path, case: str) -> None:
    try:
        family.templates(directory)
    except ValueError as exc:
        require(str(exc) == "stale production template", str(exc))
        print("rejected", family.entry, case)
    else:
        raise ValueError(f"{family.entry}: accepted {case}")


def check(family: Family, original: bytes, candidate: bytes) -> None:
    # The portable reader follows imports instead of the driver's leaf list.
    _, proof = sources(family.entry)
    names = {"InductionSelect": "DriverSelect", "ParametricBase": family.induction + "Base",
             "ParametricStep": family.induction + "Step"}
    current = {names.get(module, module): sha256(path.read_bytes()).hexdigest()
               for module, path in proof.items() if module != family.checker}
    before = dict(current, ParametricInput=sha256(original).hexdigest())
    after = dict(current, ParametricInput=sha256(candidate).hexdigest())
    old = replace(family, templates_sha=M8[family.entry])
    rejected = replace(family, templates_sha=CANDIDATE[family.entry])
    versions = (("M8", old, original, before), ("#587", rejected, candidate, after),
                ("repair", family, proof["ParametricInput"].read_bytes(), current))
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for path in proof.values():
            shutil.copyfile(path, stage / path.name)
        for label, expected, body, mapping in versions:
            pin = fingerprint(mapping)
            print(family.entry, label, len(mapping), pin, flush=True)
            require(pin == expected.templates_sha, f"{family.entry}: unexpected {label} map")
            (stage / "ParametricInput.lean").write_bytes(body)
            require(expected.templates(stage) == mapping, "driver and independent map disagree")
            for other, stale, _, _ in versions:
                if label != other:
                    reject(stale, stage, f"{other} pin on {label} input")
            with (stage / "DriverUniversal.lean").open("ab") as stream:
                stream.write(b"\n")
            reject(expected, stage, f"{label} unrelated template drift")
            shutil.copyfile(proof["DriverUniversal"], stage / "DriverUniversal.lean")


def probe(runner: Path, modules: Path, out: Path, family: Family,
          original: bytes, candidate: bytes) -> None:
    """Render independent scripts, so a rejected proof cannot mask its baseline."""
    name = Path(family.entry).stem
    report = json.loads((PILOT / "portable/examples" / (name + ".json")).read_bytes())
    graph = encode(report["surface"])
    require(sha256(graph).hexdigest() == family.export_sha, "wrong probe graph")
    _, proof = sources(family.entry)
    repair = proof["ParametricInput"].read_bytes()
    for version, body in (("m8", original), ("587", candidate), ("repair", repair)):
        work = out / (name + "-" + version)
        work.mkdir(mode=0o700)
        (work / "surface.json").write_bytes(graph)
        (work / "selection").write_text(family.model)
        (work / "family").write_text(family.carrier)
        (work / "ParametricInput.lean").write_bytes(body)
        lines = ["#!/usr/bin/env bash", "set -euo pipefail", "cd " + shlex.quote(str(work))]
        dispatch = ("InductionSelect", "ParametricInput", "FamilyPasses", "FamilyDispatcher")
        for module in (proof if version == "repair" else dispatch):
            if module != "ParametricInput":
                shutil.copyfile(proof[module], work / (module + ".lean"))
            lines.append(shlex.join(["python3", "-B", str(runner), "--lean-path", f"{work}:{modules}",
                                     str(LEAN), "-j1", "-M16384", "-DwarningAsError=true",
                                     "-o", module + ".olean", module + ".lean"]))
        (work / "guarded.sh").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    require(len(sys.argv) in (1, 4), "expected no arguments or runner, modules and output")
    if len(sys.argv) == 4:
        runner, modules, out = map(Path, sys.argv[1:])
        require(runner.is_absolute() and runner.parts[-2:] == ("delivery-v2", "lane_lean.py")
                and modules.is_absolute() and (modules / "FamilySegments.olean").is_file()
                and out.is_relative_to("/private/tmp") and out.resolve() == out
                and ":" not in str(out) + str(modules), "invalid proof paths")
        out.mkdir(mode=0o700)
    require(M8.keys() == CANDIDATE.keys() == FAMILIES.keys(), "unexpected M8 inventory")
    original = subprocess.check_output(["git", "show", BASE + ":./ParametricInput.lean"], cwd=PILOT)
    body = subprocess.check_output(["git", "show", REVISION + ":./ParametricInput.lean"], cwd=PILOT)
    print("ParametricInput", sha256(original).hexdigest(),
          "->", sha256(body).hexdigest())
    for registered in FAMILIES.values():
        check(registered, original, body)
        if len(sys.argv) == 4:
            probe(runner, modules, out, registered, original, body)
