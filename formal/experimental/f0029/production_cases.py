"""Installed publish acceptance and independent replay of the exact CLI packet."""

from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from blind_evidence import export, request, verify_proof, wire
from blind_review import recheck, verify
from cohort_induction import installed_tools
from driver import LEAN, VERSION, digest, encode, require
from driver_cases import check, expect
from driver_report import report_for
from production import COMMON, LEAVES, templates
from record_family_cases import PUBLISH


def certify(installation: Path, source: Path, code: int = 0) -> dict:
    return check(installation / "spock", source, "workers", code, "--family", "Worker")


def replay(installation: Path, row: dict, out: Path) -> dict:
    tools = installation / "proof-only"
    report = row["evidence"]
    require(row["strategy"] == "parametric" and "production" in row["artifact"],
            "expected a production-backed family receipt")
    require(all(item["status"] == "established" for item in report["claims"] + report["mandatory"]),
            "unestablished obligation")
    body = PUBLISH.read_bytes()
    case = dict(entry=PUBLISH.name, model="workers", carrier="Worker",
                files={PUBLISH.name: digest(body)})
    identity = report["identity"]
    expect(identity["tools"], installed_tools(installation))
    surface = export(installation, {PUBLISH.name: body}, case, identity["graph"])
    q = request(row, surface, case)
    artifact = row["artifact"]
    # Check the existing induction contract and the extra guarantee separately.
    induction = {k: v for k, v in artifact.items() if k != "production"}
    verify_proof(dict(row, artifact=induction), q)
    expect(artifact["subject"], dict(entry=PUBLISH.name, selection="workers", carrier="Worker",
                                     anchor=2, stem="w", generated=0, deadlock=True,
                                     invariants=[["State", "recorded"]], assumptions=[], inductive=[]))
    expect(artifact["production"], dict(
        schema="vrai.production-elab-safe/1", model="workers", carrier="Worker",
        anchor=2, claim="every_positive_n", source=digest(body), graph=identity["graph"],
        export=digest(encode(surface)), request=digest(encode(q)), toolchain=VERSION,
        lean=digest(LEAN.read_bytes()), templates=templates(tools)))
    packet = dict(request=q, artifact=artifact)
    expect(digest(wire(packet)), report["receipt"])
    recheck(tools, wire(packet), report, out)
    print("rechecked", report["receipt"], len(COMMON + LEAVES), "templates")
    return packet


def corruptions(tools: Path, packet: dict, out: Path) -> None:
    def reject(name: str, changed: dict, reason: str = "wrong production binding") -> None:
        result = verify(tools, wire(changed), out / name)
        require(result.returncode != 0 and not result.stdout and
                ("ValueError: " + reason).encode() in result.stderr,
                f"{name} did not refuse at the expected boundary: {result.stderr[-500:]!r}")
        print("rejected", name)

    changed = deepcopy(packet)
    changed["request"]["surface"]["files"][0]["ast"]["items"].pop()
    reject("export", changed, "wrong production export")
    changed = deepcopy(packet)
    changed["request"]["identity"]["graph"] = "0" * 64
    reject("source", changed)
    changed = deepcopy(packet)
    changed["request"]["identity"]["model"]["binding"]["model"] = "elsewhere"
    reject("selection", changed, "selection")
    changed = deepcopy(packet)
    changed["artifact"]["production"]["model"] = "elsewhere"
    reject("model", changed)
    changed = deepcopy(packet)
    changed["request"]["requests"][0]["key"]["name"] = "State::replacement"
    reject("invariant", changed)
    changed = deepcopy(packet)
    changed["request"]["mandatory"].remove("deadlock")
    reject("deadlock", changed)
    changed = deepcopy(packet)
    changed["request"]["identity"]["invocation"] += "x"
    reject("invocation", changed)
    changed = deepcopy(packet)
    changed["artifact"]["production"]["templates"]["FamilyElabSafe"] = "0" * 64
    reject("template", changed)
    changed = deepcopy(packet)
    changed["artifact"]["production"]["anchor"] = 3
    reject("anchor", changed)
    changed = deepcopy(packet)
    del changed["artifact"]["production"]
    reject("downgrade", changed)


def disposable(installation: Path, stage: Path) -> Path:
    """Keep all mutations local. The CLI discovers its tools beside the executable."""
    stage.mkdir()
    shutil.copy(installation / "spock", stage)
    tools = stage / "proof-only"
    tools.mkdir()
    for item in (installation / "proof-only").iterdir():
        if item.suffix in (".py", ".lean", ".json", ".spock"):
            shutil.copy(item, tools)
        else:
            (tools / item.name).symlink_to(item)
    return tools


def imports_only(template: Path) -> bytes:
    return b"".join(line for line in template.read_bytes().splitlines(keepends=True)
                    if line.startswith(b"import "))


def substituted_install(installation: Path, other: Path, graph: str, expected_export: str) -> None:
    """Rebuilding must not bless a different fixture or empty endpoint proofs."""
    body = other.read_bytes()
    case = dict(entry=other.name, model="workers", files={other.name: digest(body)})
    surface = export(installation, {other.name: body}, case, graph)
    expect(digest(encode(surface)), expected_export)

    here = Path(__file__).resolve().parent
    pilot = other.parent / "pilot"
    (pilot / "fixtures").mkdir(parents=True)
    shutil.copy(other, pilot / "fixtures")
    for name in ("justfile", "driver.py", "production.py"):
        shutil.copy(here / name, pilot)
    for template in here.glob("*.lean"):
        (pilot / template.name).symlink_to(template)
    tools = installation / "proof-only"

    def reject(name: str, reason: bytes) -> None:
        target = other.parent / name
        result = subprocess.run(["just", "experimental-driver-install", (tools / "runner").read_text(),
                                 (tools / "modules").resolve(), tools / "surface_ast_dump",
                                 installation / "spock", target], cwd=pilot, capture_output=True)
        require(result.returncode != 0 and reason in result.stderr
                and not (target / "proof-only/production.json").exists(),
                f"expected {name} refusal, got exit {result.returncode}: {result.stderr[-500:]!r}")
        print("rejected pre-install", name)

    reject("substitution with identical export", b"expected reviewed publish fixture")
    shutil.copy(PUBLISH, pilot / "fixtures")
    checker = pilot / "ProductionEndpoints.lean"
    checker.unlink()
    checker.write_bytes(imports_only(here / checker.name))
    reject("imports-only endpoint checker", b"stale production endpoint checker")
    shutil.copy(here / checker.name, checker)
    for name in ("FamilyElabSafe.lean", "FamilyPublishSafe.lean"):
        (pilot / name).unlink()
        (pilot / name).write_bytes(imports_only(here / name))
    reject("imports-only endpoints", b"stale production template")


def manifest_controls(installation: Path, other: Path) -> None:
    stage = other.parent / "damaged"
    path = disposable(installation, stage) / "production.json"
    original = json.loads(path.read_bytes())
    missing = original.copy()
    del missing["source"]
    graph = digest(encode([other.name, {other.name: other.read_text()}, []]))
    require(graph != original["graph"], "expected distinct source graph")

    def refuse(name: str, source: Path) -> None:
        row = certify(stage, source, 150)
        require("inconsistent production source" in row["error"], f"{name}: {row['error']}")
        print("rejected", name)

    for name, source, metadata in (
        ("missing source", PUBLISH, missing),
        ("zero source", PUBLISH, dict(original, source="0" * 64)),
        ("crossed graph", other, dict(original, graph=graph)),
    ):
        path.write_bytes(encode(metadata))
        refuse(name, source)
    path.write_bytes(encode(original))
    (path.parent / PUBLISH.name).write_bytes(other.read_bytes())
    refuse("changed retained source", PUBLISH)
    path.write_bytes(encode(dict(original, source=digest(other.read_bytes()), graph=graph)))
    refuse("changed retained source and both digests", other)
    substituted_install(installation, other, graph, original["export"])

    shutil.copy(PUBLISH, path.parent)
    for name in ("FamilyElabSafe", "FamilyPublishSafe"):
        template = path.parent / (name + ".lean")
        template.write_bytes(imports_only(template))
        original["templates"][name] = digest(template.read_bytes())
    path.write_bytes(encode(original))
    row = certify(stage, PUBLISH, 150)
    require("stale production template" in row["error"], row["error"])
    print("rejected imports-only endpoints with matching manifest")


def cases(installation: Path, out: Path) -> None:
    tools = installation / "proof-only"
    out.mkdir(mode=0o700)
    # Even a byte-only change at the same path with the same AST is a different source.
    with TemporaryDirectory(dir="/private/tmp") as folder:
        other = Path(folder) / PUBLISH.name
        other.write_bytes(PUBLISH.read_bytes() + b"\n")
        manifest_controls(installation, other)
        row = certify(installation, PUBLISH)
        (out / "report.json").write_text(json.dumps(row, indent=2, allow_nan=False))
        packet = replay(installation, row, out)
        corruptions(tools, packet, out)
        fallback = certify(installation, other)
        require("production" not in fallback["artifact"], "silently upgraded different source")
        expect(fallback["evidence"]["method"], "parametric_induction")
        expect(fallback["artifact"]["subject"], row["artifact"]["subject"])


if __name__ == "__main__":
    installation = Path(sys.argv[1]).resolve(strict=True)
    out = Path(sys.argv[2])
    if len(sys.argv) == 3:
        cases(installation, out)
    else:
        saved, = sys.argv[3:]
        row = report_for(Path(saved).read_bytes(), 0, PUBLISH.name, "workers", "auto")
        out.mkdir(mode=0o700)
        replay(installation, row, out)
