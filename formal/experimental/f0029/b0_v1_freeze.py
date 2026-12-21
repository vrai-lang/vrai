"""Read-only freeze and paired result checks for the experiment custodian."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
stage = runpy.run_path(str(HERE / "rust_search_stage.py"))
digest = stage["digest"]
require = stage["require"]


def profile(directory: Path, source: bool) -> dict:
    checker = directory / "checker"
    manifest = checker / "manifest.json"
    seal = digest(manifest)
    require((directory / "seal").read_text().strip() == seal, "manifest seal changed")
    hashes = json.loads(manifest.read_bytes())["hashes"]
    members = {str(p.relative_to(checker)) for p in checker.rglob("*") if p.is_file()}
    require(members == {"manifest.json", *(p for p in hashes if not Path(p).is_absolute())},
            "checker file inventory changed")
    for name, expected in hashes.items():
        require(digest(checker / name) == expected, "checker or tool changed")
    pin = (checker / "sources.sha256").read_text().strip()
    require(pin == stage["SOURCE_PIN" if source else "PIN"], "wrong source pin")
    require(("front/source/plan.json" in hashes) == source and
            ("front/record/plan.json" in hashes) == source, "wrong installed selection")
    modules = {name: value for name, value in hashes.items() if name.endswith(".olean")}
    require(len(modules) == (393 if source else 386), "proof library changed")
    return dict(seal=seal, sources=pin, modules=len(modules),
                library=sha256(json.dumps(modules, sort_keys=True).encode()).hexdigest())


def freeze(root: Path) -> dict:
    install = root / "install"
    return dict(source=profile(install, True), reference=profile(root / "legacy", False),
                cli=digest(install / "spock"), exporter=digest(install / "surface_ast_dump"),
                build=digest(install / "build.txt"), pending=digest(
                    HERE.parents[2] / "ci/experimental/f0029/b0-review.json"))


def exclusions(left: Path, installation: Path) -> None:
    constants = json.loads((left / "verified-constants.json").read_bytes())
    modules = json.loads((left / "verified-imports.json").read_bytes())
    require(len(constants) == len(dict(constants)) and
            dict(constants).get("F0029.RustSearch.Run.verified") == "RustSearchVerify",
            "incomplete gate inventory")
    names = {n for entry in constants for n in entry} | {m for m, _ in modules}
    require(not any((name + ".").startswith(("Pipeline.Surface.Tr.", "Pipeline.Surface.Verify."))
                    for name in names), "legacy dependency in source proof")
    driver = runpy.run_path(str(installation / "checker/rust_search_check.py"))
    plan = json.loads((installation / "checker/front/source/plan.json").read_bytes())
    for stage_name in ("verified", "selection"):
        driver["compiled_imports"](left / (stage_name + "-imports.json"), plan[stage_name])
    require((left / "contract").read_bytes() == (left / "route").read_bytes() == b"vrai.b0-source/1",
            "wrong selection")


def pair(root: Path, frozen: dict, expected: dict, report: dict) -> str:
    claim = report["claim"]
    packet = claim["input"]
    require(re.fullmatch("[a-f0-9]{64}", packet), "invalid packet identifier")
    left, right = (root / name / packet for name in ("proofs", "reference"))
    exclusions(left, root / "install")
    data = (left / "rust-run.json").read_bytes()
    require(sha256(data).hexdigest() == packet and (right / "rust-run.json").read_bytes() == data,
            "different packets")
    original = json.loads(data)["requested"]
    run = original.pop("run")
    original.pop("tools")
    require(expected == original and run == report["invocation"], "different invocation or identity")
    result = (left / "verified.json").read_bytes()
    require(result == (right / "verified.json").read_bytes() and
            result == (left / "proposal.json").read_bytes() == (right / "proposal.json").read_bytes()
            and all((base / "RustSearchVerify.olean").is_file() for base in (left, right)),
            "different verified response or missing proof")
    answer = json.loads(result)
    require(answer["run"] == run and answer["model"] == expected["model"] and
            claim == dict(schema="vrai.rust-search-claim/2", contract="vrai.b0-source/1",
                          input=packet, **answer) and
            json.loads((right / "legacy-claim.json").read_bytes()) ==
            dict(schema="vrai.rust-search-claim/1", input=packet, **answer), "unpaired claims")
    identity = report["evidence"]["identity"]
    require(identity["tools"] == dict(checker=frozen["source"]["seal"], spock=frozen["cli"],
                                      exporter=frozen["exporter"]) and
            identity["graph"] == expected["graph"] and identity["settings"] == expected["settings"]
            and identity["certification"]["strategy"] == claim["contract"]
            and identity["invocation"] == run and report["order"]["status"] == "eligible"
            and report["order"]["packet_sha256"] == packet, "wrong installation or packet")
    kind = answer["result"]["kind"]
    strict, verdict, raw = {"closure": (0, "certified", 0),
                            "invariant": (1, "certified_violation", 12)}[kind]
    require((report["exit"], report["verdict"], report["engine"]["exit"]) == (strict, verdict, raw)
            and report["error"] is None, "uncertified outcome")
    return run


def cohort(root: Path, manifest: Path, pin: str, reports: Path) -> None:
    require(digest(manifest) == pin, "census manifest changed")
    census = json.loads(manifest.read_bytes())
    expected = census["eligible"]
    frozen = freeze(root)
    require(frozen == census["freeze"], "candidate changed")
    require(len(expected) == len({json.dumps(x, sort_keys=True) for x in expected}),
            "duplicate census identity")
    require({p.name for p in reports.iterdir()} == {f"{i}.json" for i in range(len(expected))},
            "missing or extra observation")
    print("eligible identities", len(expected), flush=True)
    runs = set()
    failures = 0
    for i, identity in enumerate(expected):
        try:
            report = json.loads((reports / f"{i}.json").read_bytes())
            run = pair(root, frozen, identity, report)
            require(run not in runs, "repeated invocation")
            runs.add(run)
        except (KeyError, ValueError, TypeError, OSError):
            failures += 1
            print("unpaired observation", i, flush=True)
    print("paired", len(runs), "unpaired", failures)
    require(failures == 0, "incomplete corpus comparison")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(json.dumps(freeze(Path(sys.argv[1])), sort_keys=True))
    elif len(sys.argv) == 5:
        cohort(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
    else:
        sys.exit("expected installation root or root, sealed census, digest and reports")
