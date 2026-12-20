"""Graph-independent inventory for the #576 installed challenge."""

import hashlib
import json
from pathlib import Path
import shutil
import sys

from blind import command, installation_lock, save, sha as is_digest
from cohort_sources import ROOT, git
from driver import LEAN, PRODUCTION_LEAVES, decode, digest, require
from installed.package import source as production_source

HERE = Path(__file__).resolve().parent
DRIVER = "51f760bf4a45f6a8c1cb14b837f3289120eb0420"
# The installed gate imports the #577 audit from its own revision. The
# shared cache also retains one module removed after M7. Pin both sources
# separately from the hashes of the installed objects.
HISTORICAL = {
    "StatementAudit.lean": ("15262f66e1ae884992ecea57a338db79cf1342b3",
                            "21478da927c1b2a1debf348dc3c4399ea5dd80438a72e3f124db166b05947e95"),
    "FamilyGuardOutcomes.lean": ("71d8898965bd062339e1afdad4a2ff59213fd20f",
                                 "dbc0d754337b8ae3a92f77baa6970a4da7ea8602c6e6bd5602a94238ac21aec2"),
}
SHEET = "df6aa31b329e4a994baeb0b9b3e1f65a00cc3f80701a35f1c164eac6ba5d262e"
TEMPLATES = {
    "DriverCTI", "DriverGenerate", "DriverProbe", "DriverReplay", "DriverResult",
    "DriverSelect", "DriverUniversal", "FilteredGenerate", "FilteredVerify", "FiniteVerify",
    "InductionAdvance", "InductionBase", "InductionInput", "InductionSafety",
    "ParametricBase", "ParametricInput", "ParametricStep", "RecordBase", "RecordStep",
    "FamilyActionEvidence", "FamilyStartEvidence", "FamilyPredicateEvidence",
    "FamilyModelEvidence", "FamilyInductionEvidence",
}


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def project_sources(modules: Path) -> dict[str, str]:
    """Cover every installed project object, including the finite verifier."""
    sources = {}
    for path in modules.rglob("*"):
        if path.is_dir():
            continue
        rel = path.relative_to(modules)
        require(path.suffix == ".olean" and not path.is_symlink(), f"unexpected object {rel}")
        leaf = rel.with_suffix(".lean")
        if leaf.as_posix() in HISTORICAL:
            revision, expected = HISTORICAL[leaf.as_posix()]
            ref = f"{revision}:formal/experimental/f0029/{leaf}"
            require(digest(git("show", ref)) == expected, f"changed historical source {ref}")
            sources[ref] = expected
            continue
        if leaf == Path("Audit.lean") or leaf.parts[0] == "CertifiedRun":
            source = ROOT / "formal/experimental/certified" / leaf
        elif leaf.parts[0] == "Certificate273":
            source = ROOT / "formal" / leaf
        elif (HERE.parent / leaf).is_file():
            source = HERE.parent / leaf
        else:
            source = ROOT / "formal" / rel.parts[0].removesuffix(".olean") / leaf
        require(source.is_file(), f"unmapped installed object {rel}")
        sources[str(source.relative_to(ROOT))] = sha(source)
    require(sources and len(sources) == len(list(modules.rglob("*.olean"))), "module inventory")
    return sources


def inventory(installation: Path) -> dict:
    proof = installation / "proof-only"
    require({p.stem for p in proof.glob("*.lean")} == TEMPLATES, "installed template inventory")
    production = proof / "production"
    require({p.stem for p in production.glob("*.lean")} == set(PRODUCTION_LEAVES),
            "expected the complete production installation")
    for leaf in PRODUCTION_LEAVES:
        require((production / f"{leaf}.lean").read_bytes() == production_source(leaf),
                f"changed production template {leaf}")
    runner = Path((proof / "runner").read_text().strip())
    require(runner == Path("/Users/vera/github/vrai/.codex-fleet/delivery-v2/lane_lean.py"),
            "unexpected lane runner")
    require((proof / "python").samefile(sys.executable), "different installed interpreter")
    just = shutil.which("just")
    require(just is not None, "missing just")
    tools = [Path(sys.executable).resolve(), Path(just).resolve(), LEAN,
             runner, runner.with_name("lean_guard.py"), runner.with_name("cargo_guard.py")]
    sheet = ROOT / "docs/research/f0029-whole-family-author.md"
    require(sha(sheet) == SHEET, "changed author instructions")
    harness = [sheet, HERE / "justfile", HERE / "freeze.py", HERE / "trial.py", HERE / "test_protocol.py",
               HERE / "Scoring.md", HERE / "Preregistration.md", HERE / "test_scorer.py",
               HERE.parent / "installed/package.py", HERE.parent / "installed/justfile",
               HERE / "development.py", HERE / "timing_regression.py", HERE.parent / "justfile",
               ROOT / "formal/TypedTLA/lean-toolchain", ROOT / "spock/Cargo.lock"]
    harness.extend(HERE.parent / name for name in (
        "blind.py", "blind_evidence.py", "cohort.py", "cohort_induction.py",
        "cohort_packet.py", "cohort_sources.py", "driver.py", "driver_report.py"))
    commands = {}
    for role in ("safe", "mutant"):
        case = {"entry": f"<{role}.spock>", "model": "<model>"}
        if role == "safe":
            case["carrier"] = "<carrier>"
        commands[role] = command(installation, Path("<source-directory>"), case)
    return dict(installation=str(installation), commands=commands,
                files={str(p.relative_to(installation)): sha(p) for p in installation.rglob("*")
                       if p.is_file()},
                sources=project_sources(proof / "modules"),
                harness={str(p.relative_to(ROOT)): sha(p) for p in harness},
                tools={str(p): sha(p) for p in tools})


def capture_root(manifest: Path) -> Path:
    # Keep each one-shot directory outside the shared, read-only installation.
    return manifest.parent.resolve(strict=True) / "challenge576-first"


def create(installation: Path, driver_revision: str, destination: Path) -> None:
    require(not git("status", "--porcelain"), "expected a clean protocol checkout")
    require(driver_revision == DRIVER, "expected the accepted production revision")
    root = capture_root(destination)
    require(not root.exists() and not root.is_relative_to(installation), "invalid trial directory")
    revision = git("rev-parse", "HEAD").decode().strip()
    for part in ["spock", "formal/Pipeline", "formal/TypedTLA", "formal/Surface",
                 "formal/Certificate273", "formal/experimental/certified"]:
        require(git("rev-parse", f"{driver_revision}:{part}") == git("rev-parse", f"HEAD:{part}"),
                f"changed {part} since installation")
    require(not git("diff", "--name-only", driver_revision, "HEAD", "--",
                    "formal/experimental/f0029/*.lean"), "changed Lean sources since installation")
    inv = inventory(installation)
    lock = installation_lock(installation, driver_revision, revision)
    manifest = dict(protocol="576/2", capture_root=str(root), inventory=inv, lock=lock)
    print(save(destination, (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()))


def verify(manifest: Path, expected: str) -> tuple[Path, dict]:
    raw = manifest.read_bytes()
    require(is_digest(expected) and digest(raw) == expected, "unexpected freeze digest")
    pins = decode(raw)
    require(pins["protocol"] == "576/2" and pins["lock"]["revision"] == DRIVER, "unexpected protocol")
    require(pins["capture_root"] == str(capture_root(manifest)), "changed trial directory")
    inv, lock = pins["inventory"], pins["lock"]
    installation = Path(inv["installation"]).resolve(strict=True)
    # Compare installed bytes before allowing the pin reporter to execute.
    require(inventory(installation) == inv, "changed installation or challenge dependencies")
    require(installation_lock(installation, lock["revision"], lock["protocol_revision"]) == lock,
            "changed protocol or tool identity")
    return installation, lock["tools"]


if __name__ == "__main__":
    action, path, arg, *rest = sys.argv[1:]
    if action == "create" and len(rest) == 1:
        create(Path(path).resolve(strict=True), arg, Path(rest[0]))
    elif action == "verify" and not rest:
        verify(Path(path), arg)
        print("Verified #576 installation and protocol")
    else:
        raise SystemExit("expected create or verify")
