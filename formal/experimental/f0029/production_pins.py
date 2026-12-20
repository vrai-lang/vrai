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

# Candidate fingerprints only. The driver never imports this test.
REVISION = "f1313cc98c10c8ae6ce03a5e016da3395ca135fa"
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


def check(family: Family, candidate: bytes) -> None:
    # The portable reader follows imports instead of the driver's leaf list.
    _, proof = sources(family.entry)
    names = {"InductionSelect": "DriverSelect", "ParametricBase": family.induction + "Base",
             "ParametricStep": family.induction + "Step"}
    before = {names.get(module, module): sha256(path.read_bytes()).hexdigest()
              for module, path in proof.items() if module != family.checker}
    require(fingerprint(before) == family.templates_sha and family.templates(PILOT) == before,
            f"{family.entry}: M8 source map differs from the installed contract")
    after = dict(before, ParametricInput=sha256(candidate).hexdigest())
    pin = fingerprint(after)
    print(family.entry, len(before), fingerprint(before), "->", pin, flush=True)
    require(pin == CANDIDATE[family.entry], f"{family.entry}: unexpected #587 map")
    updated = replace(family, templates_sha=pin)
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for path in proof.values():
            shutil.copyfile(path, stage / path.name)
        (stage / "ParametricInput.lean").write_bytes(candidate)
        reject(family, stage, "stale M8.2 pin on #587 input")
        require(updated.templates(stage) == after, "driver and independent map disagree")
        reject(updated, PILOT, "#587 pin on stale input")
        with (stage / "DriverUniversal.lean").open("ab") as stream:
            stream.write(b"\n")
        reject(updated, stage, "unrelated template drift")


def probe(runner: Path, modules: Path, out: Path, family: Family, candidate: bytes) -> None:
    """Render two independent scripts, so a rejected proof cannot mask its baseline."""
    name = Path(family.entry).stem
    report = json.loads((PILOT / "portable/examples" / (name + ".json")).read_bytes())
    graph = encode(report["surface"])
    require(sha256(graph).hexdigest() == family.export_sha, "wrong probe graph")
    for version, body in (("m8", (PILOT / "ParametricInput.lean").read_bytes()), ("587", candidate)):
        work = out / (name + "-" + version)
        work.mkdir(mode=0o700)
        (work / "surface.json").write_bytes(graph)
        (work / "selection").write_text(family.model)
        (work / "ParametricInput.lean").write_bytes(body)
        lines = ["#!/usr/bin/env bash", "set -euo pipefail", "cd " + shlex.quote(str(work))]
        for module in ("InductionSelect", "ParametricInput", "FamilyPasses", "FamilyDispatcher"):
            if module != "ParametricInput":
                source = "DriverSelect" if module == "InductionSelect" else module
                shutil.copyfile(PILOT / (source + ".lean"), work / (module + ".lean"))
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
    require(CANDIDATE.keys() == FAMILIES.keys(), "unexpected M8 inventory")
    body = subprocess.check_output(["git", "show", REVISION + ":./ParametricInput.lean"], cwd=PILOT)
    print("ParametricInput", sha256((PILOT / "ParametricInput.lean").read_bytes()).hexdigest(),
          "->", sha256(body).hexdigest())
    for registered in FAMILIES.values():
        check(registered, body)
        if len(sys.argv) == 4:
            probe(runner, modules, out, registered, body)
