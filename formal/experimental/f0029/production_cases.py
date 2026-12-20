"""Installed family acceptance and independent replay of the exact CLI packet."""

from copy import deepcopy
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from blind_evidence import export, request, verify_proof, wire
from blind_review import recheck, verify
from bounded_family_cases import SOURCE as BOUNDED
from cohort_induction import installed_tools
from driver import LEAN, VERSION, digest, encode, require
from driver_cases import check, expect
from driver_report import report_for
from finite_cases import SPECS
from production import FAMILIES, check_saved_settings
from record_family_cases import PUBLISH


@dataclass(frozen=True)
class Case:
    path: Path
    model: str
    carrier: str
    anchor: int
    stem: str
    deadlock: bool
    invariant: str
    generated: tuple[str, ...]
    checker: str


CASES = {case.path.name: case for case in (
    Case(PUBLISH, "workers", "Worker", 2, "w", True, "State::recorded", (), "ProductionEndpoints"),
    Case(SPECS / "tcommit.spock", "three_rms", "RM", 3, "r", False, "State::consistent", (), "TcommitEndpoints"),
    Case(BOUNDED, "workers", "Worker", 2, "w", True, "State::recorded", ("(declared types)",), "BoundedEndpoints"),
)}


def certify(installation: Path, source: Path, code: int = 0) -> dict:
    case = CASES[source.name]
    return check(installation / "spock", source, case.model, code, "--family", case.carrier)


def replay(installation: Path, row: dict, out: Path, source: Path | None = None) -> dict:
    tools = installation / "proof-only"
    report = row["evidence"]
    require(row["strategy"] == "parametric" and "production" in row["artifact"],
            "expected a production-backed family receipt")
    require(all(item["status"] == "established" for item in report["claims"] + report["mandatory"]),
            "unestablished obligation")
    identity = report["identity"]
    entry = identity["model"]["entry"]
    case = CASES[entry]
    source = case.path if source is None else source.resolve(strict=True)
    require(source.name == entry, "wrong production entry")
    body = source.read_bytes()
    subject = dict(entry=entry, model=case.model, carrier=case.carrier, files={entry: digest(body)})
    expect(identity["tools"], installed_tools(installation))
    surface = export(installation, {entry: body}, subject, identity["graph"])
    q = request(row, surface, subject)
    require(row["requested_strategy"] == "auto" and row["retry_budget"] is None
            and len(row["attempts"]) == 1 and row["attempts"][0]["settings"] == identity["settings"],
            "wrong production attempt")
    check_saved_settings(installation, source, q)
    artifact = row["artifact"]
    induction = {k: v for k, v in artifact.items() if k != "production"}
    verify_proof(dict(row, artifact=induction), q)
    expect(artifact["subject"], dict(entry=entry, selection=case.model, carrier=case.carrier,
            anchor=case.anchor, stem=case.stem, generated=len(case.generated), deadlock=case.deadlock,
            invariants=[case.invariant.split("::")], assumptions=[], inductive=[]))
    expected = dict(schema="vrai.production-elab-safe/2", entry=entry, model=case.model,
                    carrier=case.carrier, anchor=case.anchor, claim="every_positive_n",
                    generated=list(case.generated), invariants=[case.invariant], deadlock=case.deadlock,
                    source=digest(body), graph=identity["graph"], export=digest(encode(surface)),
                    request=digest(encode(q)), toolchain=VERSION, lean=digest(LEAN.read_bytes()),
                    endpoint=case.checker, endpoint_sha256=digest((tools / (case.checker + ".lean")).read_bytes()),
                    templates=FAMILIES[entry].templates(tools))
    expect(encode(artifact["production"]), encode(expected))
    packet = dict(request=q, artifact=artifact)
    expect(digest(wire(packet)), report["receipt"])
    start = monotonic()
    recheck(tools, wire(packet), report, out)
    elapsed = monotonic() - start
    guard = json.loads((out / "recheck.stderr").read_bytes())
    stats = dict(entry=entry, receipt=report["receipt"], templates=len(expected["templates"]),
                 verify_seconds=elapsed, guard_seconds=sum(p["wall"] for p in guard),
                 peak_bytes=max(p["peak_bytes"] for p in guard))
    (out / "metrics.json").write_text(json.dumps(stats, indent=2))
    print("rechecked", report["receipt"], stats["templates"], "templates", stats, flush=True)
    return packet


def replay_saved(installation: Path, out: Path, saved: str, source: str = "") -> None:
    # Path strips trailing / and /. even when the preceding component is a file.
    require(os.path.isfile(saved), "invalid report path")
    require(not source or os.path.isfile(source), "invalid source path")
    raw = Path(saved).read_bytes()
    case = CASES[json.loads(raw)["evidence"]["identity"]["model"]["entry"]]
    row = report_for(raw, 0, case.path.name, case.model, "auto")
    out.mkdir(mode=0o700)
    replay(installation, row, out, Path(source) if source else None)


def replay_path_controls(installation: Path, out: Path) -> None:
    saved = str(out / "report.json")
    source = str(PUBLISH)
    for suffix in ("/", "/."):
        for kind, report, entry in (("source", saved, source + suffix),
                                    ("report", saved + suffix, source)):
            target = out / f"invalid-{kind}-{len(suffix)}"
            try:
                replay_saved(installation, target, report, entry)
            except ValueError as error:
                require(str(error) == f"invalid {kind} path" and not target.exists(),
                        f"expected refusal before replay, got {error}")
                print("rejected", kind, "path ending in", suffix)
            else:
                raise ValueError(f"accepted {kind} path ending in {suffix}")


def resealed_settings(installation: Path, case: Case, row: dict, packet: dict, out: Path) -> None:
    """A consistent attempt, request hash and receipt cannot authenticate settings."""
    changed = deepcopy(row)
    changed["attempts"][0]["settings"] = changed["evidence"]["identity"]["settings"] = "0" * 64
    q = dict(packet["request"], identity=changed["evidence"]["identity"])
    changed["artifact"]["production"]["request"] = digest(encode(q))
    changed["evidence"]["receipt"] = digest(wire(dict(request=q, artifact=changed["artifact"])))
    saved = report_for(wire(changed), 0, case.path.name, case.model, "auto")
    target = out / "resealed-settings"
    target.mkdir()
    try:
        replay(installation, saved, target)
    except ValueError as error:
        require(str(error) == "wrong production settings" and not (target / "packet.json").exists(),
                f"expected settings rejection before proof replay, got {error}")
        print("rejected resealed-settings", case.path.name)
        return
    raise ValueError(f"accepted resealed settings for {case.path.name}")


def rejected(tools: Path, path: Path, packet: dict, reason: str = "wrong production binding") -> None:
    result = verify(tools, wire(packet), path)
    require(result.returncode != 0 and not result.stdout and
            ("ValueError: " + reason).encode() in result.stderr,
            f"{path.name} did not refuse at the expected boundary: {result.stderr[-500:]!r}")
    print("rejected", path.name)


def corruptions(tools: Path, packet: dict, out: Path) -> None:
    def reject(name: str, changed: dict, reason: str = "wrong production binding") -> None:
        rejected(tools, out / name, changed, reason)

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
    reject("invariant", changed, "wrong invariant")
    changed = deepcopy(packet)
    mandatory = changed["request"]["mandatory"]
    if "deadlock" in mandatory:
        mandatory.remove("deadlock")
    else:
        mandatory.append("deadlock")
    reject("deadlock", changed, "mandatory coverage")
    changed = deepcopy(packet)
    changed["request"]["requests"].clear()
    changed["artifact"]["production"]["request"] = digest(encode(changed["request"]))
    reject("dropped-request", changed, "incomplete requests")
    changed = deepcopy(packet)
    changed["request"]["mandatory"].remove("type_checks")
    reject("type-checks", changed, "mandatory coverage")
    changed = deepcopy(packet)
    changed["request"]["identity"]["settings"] = "0" * 64
    reject("settings", changed)
    changed = deepcopy(packet)
    changed["request"]["domain"]["positive_atoms"]["carrier"] += "x"
    reject("carrier", changed)
    changed = deepcopy(packet)
    changed["artifact"]["subject"]["generated"] ^= 1
    reject("generated-count", changed, "wrong production subject")
    if packet["artifact"]["production"]["generated"]:
        changed = deepcopy(packet)
        changed["artifact"]["production"]["generated"].clear()
        changed["artifact"]["subject"]["generated"] = 0
        reject("dropped-generated", changed)
        changed = deepcopy(packet)
        changed["artifact"]["production"]["generated"] = ["State::recorded"]
        changed["artifact"]["production"]["invariants"] = ["(declared types)"]
        reject("swapped-predicates", changed)
    for key in ("generated", "invariants", "endpoint_sha256"):
        changed = deepcopy(packet)
        del changed["artifact"]["production"][key]
        reject("missing-" + key, changed)
    changed = deepcopy(packet)
    changed["request"]["identity"]["invocation"] += "x"
    reject("invocation", changed)
    changed = deepcopy(packet)
    changed["artifact"]["production"]["templates"]["FamilyElabSafe"] = "0" * 64
    reject("template", changed)
    changed = deepcopy(packet)
    changed["artifact"]["production"]["anchor"] += 1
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
    pilot = other.parent / "pilot/formal/experimental/f0029"
    (pilot / "fixtures").mkdir(parents=True)
    shutil.copy(other, pilot / "fixtures")
    for case in CASES.values():
        if case.path != PUBLISH:
            target = pilot / FAMILIES[case.path.name].source
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(case.path, target)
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
    manifest = json.loads(path.read_bytes())
    original = manifest[PUBLISH.name]

    def write(metadata: dict) -> None:
        path.write_bytes(encode({**manifest, PUBLISH.name: metadata}))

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
        write(metadata)
        refuse(name, source)
    write(original)
    (path.parent / PUBLISH.name).write_bytes(other.read_bytes())
    refuse("changed retained source", PUBLISH)
    write(dict(original, source=digest(other.read_bytes()), graph=graph))
    refuse("changed retained source and both digests", other)
    substituted_install(installation, other, graph, original["export"])

    shutil.copy(PUBLISH, path.parent)
    for name in ("FamilyElabSafe", "FamilyPublishSafe"):
        template = path.parent / (name + ".lean")
        template.write_bytes(imports_only(template))
        original["templates"][name] = digest(template.read_bytes())
    write(original)
    row = certify(stage, PUBLISH, 150)
    require("stale production template" in row["error"], row["error"])
    print("rejected imports-only endpoints with matching manifest")


def source_paths(installation: Path, root: Path) -> None:
    """Check the command handed to the host before any proof process runs."""
    render = ["just", "--dry-run", "--color", "never", "certify", installation]
    invalid = subprocess.run([*render, "fixtures/bounded_publish.spock/../publish.spock"],
                             capture_output=True, text=True)
    require(invalid.returncode != 0 and "invalid source path" in invalid.stderr,
            f"expected refusal to traverse a regular file, got {invalid.stderr}")
    print("rejected file-then-parent")

    child = root / "physical" / "child"
    child.mkdir(parents=True)
    link = root / "link"
    link.symlink_to(child, target_is_directory=True)
    actual = child.parent / PUBLISH.name
    shutil.copy(PUBLISH, actual)
    shutil.copy(BOUNDED, root / PUBLISH.name)
    selected = subprocess.run([*render, link / ".." / PUBLISH.name], check=True,
                              capture_output=True, text=True)
    expect(shlex.split(selected.stderr)[:3], [str(installation / "spock"), "check", str(actual)])
    print("resolved symlink-then-parent to the physical source")


def ordinary(installation: Path, root: Path) -> None:
    """Compare the same Rust executable with and without the installed supervisor."""
    plain = root / "spock"
    shutil.copy(installation / "spock", plain)
    for case in CASES.values():
        def observe(cli: Path) -> str:
            run = subprocess.run([cli, "check", case.path, "--model", case.model, "--no-cache"],
                                 text=True, capture_output=True, check=True)
            result = re.sub(r"\d+\.\d+ s", "<time>", run.stdout + run.stderr)
            require("(ok, cached)" not in result and "answered from the cache" not in result,
                    f"cached Rust observation from {cli}: {result}")
            require("distinct states" in result and "generated" in result, result)
            return result

        before = observe(plain)
        expect(observe(installation / "spock"), before)
        print("ordinary Rust (both uncached)", case.path.name, before.splitlines()[0], flush=True)


def cases(installation: Path, out: Path) -> None:
    tools = installation / "proof-only"
    out.mkdir(mode=0o700)
    expect(set(FAMILIES), set(CASES))
    packets = {}
    with TemporaryDirectory(dir="/private/tmp") as folder:
        root = Path(folder)
        source_paths(installation, root / "paths")
        ordinary(installation, root)
        for entry, case in CASES.items():
            target = out if case.path == PUBLISH else out / case.path.stem
            if target != out:
                target.mkdir()
            other = root / entry
            other.write_bytes(case.path.read_bytes() + b"\n")
            if case.path == PUBLISH:
                manifest_controls(installation, other)
            row = certify(installation, case.path)
            (target / "report.json").write_text(json.dumps(row, indent=2, allow_nan=False))
            packet = replay(installation, row, target)
            if case.path == PUBLISH:
                replay_path_controls(installation, target)
            packets[entry] = packet
            resealed_settings(installation, case, row, packet, target)
            corruptions(tools, packet, target)
            fallback = certify(installation, other)
            require("production" not in fallback["artifact"], "silently upgraded different source")
            expect(fallback["evidence"]["method"], "parametric_induction")
            expect(fallback["artifact"]["subject"], row["artifact"]["subject"])

    for entry, packet in packets.items():
        for other, foreign in packets.items():
            if entry == other:
                continue
            prefix = Path(entry).stem + "-from-" + Path(other).stem
            crossed = deepcopy(packet)
            crossed["artifact"] = deepcopy(foreign["artifact"])
            crossed["artifact"]["production"]["request"] = digest(encode(packet["request"]))
            rejected(tools, out / prefix, crossed)
            changed = deepcopy(packet)
            for field in ("templates", "endpoint", "endpoint_sha256"):
                changed["artifact"]["production"][field] = foreign["artifact"]["production"][field]
            rejected(tools, out / (prefix + "-proof"), changed)
            if packet["artifact"]["production"]["generated"] != foreign["artifact"]["production"]["generated"]:
                changed = deepcopy(packet)
                changed["artifact"]["production"]["generated"] = foreign["artifact"]["production"]["generated"]
                rejected(tools, out / (prefix + "-generated"), changed)


if __name__ == "__main__":
    installation = Path(sys.argv[1]).resolve(strict=True)
    out = Path(sys.argv[2])
    if len(sys.argv) == 3:
        cases(installation, out)
    else:
        replay_saved(installation, out, *sys.argv[3:])
