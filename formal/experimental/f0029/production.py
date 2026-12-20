"""Experimental production ElabSafe extension for the exact publish export."""

import os
from pathlib import Path
import shutil
import subprocess

from driver import LEAN, VERSION, decode, digest, encode, pins, require, selection, strategy

# In import order, following the publish branch of experimental-family-passes.
# InductionSelect, ParametricInput, ParametricBase and ParametricStep are
# already fresh modules when the verifier reaches this list.
LEAVES = """
FamilyPasses FamilyDispatcher FamilySetup FamilyInit FamilyActions FamilyChecked
FamilyRoute FamilyAnnotations FamilyArm FamilyGoal FamilyMapField FamilyUpdate
FamilyTestTr FamilyCondition FamilyValueTr FamilyTail FamilyTranslated
FamilyAgreement FamilyEffect FamilyInitialTr FamilyInitialOutcome FamilyRecordedBody
FamilyRecordedTr FamilyRecordedEval FamilyInstance FamilyComponents FamilySettings
FamilyModelTr FamilyFullSettings FamilyFullTr FamilyAcceptedFull FamilyFrontend
FamilyOutcomeTransfer FamilyElabSafe FamilyPublishSafe
""".split()
ALIASES = {"FamilyTail": "FamilyPublishStep", "FamilyInstance": "FamilyNoTypeCheck"}
COMMON = ["DriverSelect", "ParametricInput", "RecordBase", "RecordStep", "DriverUniversal"]
WORK_NAMES = {"DriverSelect": "InductionSelect", "RecordBase": "ParametricBase", "RecordStep": "ParametricStep"}
DOMAIN = {"positive_atoms": {"carrier": "Worker"}}
ENTRY = "publish.spock"
# M4 at 7bed1dd40. A fixture change needs review alongside the proof.
REVIEWED_SHA256 = "02a05c013f4586af22f0a21f0ced8958cb4248bb5687340c4cf3f911bc79553d"
# SHA-256 of the canonical installed-name -> source SHA-256 map at ec41e3544.
REVIEWED_TEMPLATES_SHA256 = "a6dfe1c7f6c62c3af2398ce9ba3d087b77758387ace3cd3a4ac2d7d60a3b4453"
CHECKER = "ProductionEndpoints"
CHECKER_SHA256 = "d4cc1598c954be50ee57c852501d44a0ebf27020025e3bccf7e5051453ed6dec"


def templates(directory: Path, *, compiled: bool = False) -> dict[str, str]:
    names = WORK_NAMES if compiled else {}
    actual = {name: digest((directory / (names.get(name, name) + ".lean")).read_bytes())
              for name in COMMON + LEAVES}
    require(digest(encode(actual)) == REVIEWED_TEMPLATES_SHA256, "stale production template")
    require(digest((directory / (CHECKER + ".lean")).read_bytes()) == CHECKER_SHA256,
            "stale production endpoint checker")
    return actual


def source_digests(directory: Path) -> tuple[str, str]:
    # This fixture is one UTF-8 unit with no import edges. Match Local::load.
    body = (directory / ENTRY).read_bytes()
    source = digest(body)
    require(source == REVIEWED_SHA256, "inconsistent production source: expected reviewed publish fixture")
    return source, digest(encode([ENTRY, {ENTRY: body.decode()}, []]))


def checked_manifest(directory: Path) -> dict:
    manifest = decode((directory / "production.json").read_bytes())
    source, graph = source_digests(directory)
    require(manifest.get("source") == source and manifest.get("graph") == graph,
            "inconsistent production source or graph")
    require(templates(directory) == manifest.get("templates"), "stale production template manifest")
    return manifest


def install(directory: Path) -> None:
    """Run only at trusted installation. No model-specific olean is installed."""
    here = Path(__file__).resolve().parent
    shutil.copyfile(here / "fixtures" / ENTRY, directory / ENTRY)
    source, graph = source_digests(directory)
    exported = subprocess.check_output([directory / "surface_ast_dump", ENTRY],
                                       cwd=directory, env=dict(os.environ, VRAI_CAPTURE="1"))
    surface = decode(exported)
    require(surface["entry"] == ENTRY and surface["lowered"] == {"workers": None},
            "wrong production export")
    for leaf in [*LEAVES, CHECKER]:
        require(not (directory / "modules" / (leaf + ".olean")).exists(), "cached verdict")
        shutil.copyfile(here / (ALIASES.get(leaf, leaf) + ".lean"), directory / (leaf + ".lean"))
    shutil.copyfile(here / "production.py", directory / "production.py")
    manifest = dict(source=source, graph=graph, export=digest(encode(surface)),
                    templates=templates(directory), lean=digest(LEAN.read_bytes()))
    (directory / "production.json").write_bytes(encode(manifest))


def binding(directory: Path, q: dict) -> dict | None:
    manifest = checked_manifest(directory)
    if strategy(q) != "parametric" or q["domain"] != DOMAIN or selection(q) != "workers":
        return None
    identity = q["identity"]
    if identity["graph"] != manifest["graph"]:
        return None
    require(digest(encode(q["surface"])) == manifest["export"], "wrong production export")
    require(digest(LEAN.read_bytes()) == manifest["lean"], "stale production Lean")
    # Recheck the same tuple as the CLI, including the shared module tree.
    checker = digest(encode([digest((directory / "driver.py").read_bytes()),
                             digest((directory / "python").read_bytes()), pins()]))
    require(identity["tools"]["checker"] == checker, "stale production checker")
    return dict(schema="vrai.production-elab-safe/1", model=selection(q), carrier="Worker",
                anchor=2, claim="every_positive_n", toolchain=VERSION,
                request=digest(encode(q)), **manifest)


def prove(work: Path, phase: dict) -> None:
    """Charge the guarded production leaves to the universal verification phase."""
    from driver import run_leaf

    for leaf in [*LEAVES, CHECKER]:
        result = run_leaf(work, leaf, module=leaf != CHECKER)
        phase["wall"] += result["wall"]
        phase["peak_bytes"] = max(phase["peak_bytes"], result["peak_bytes"])
    # Check the actual inputs copied for this request, including the record aliases.
    templates(work, compiled=True)
