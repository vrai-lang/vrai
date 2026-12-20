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
DOMAIN = {"positive_atoms": {"carrier": "Worker"}}


def templates(directory: Path) -> dict[str, str]:
    return {name: digest((directory / (name + ".lean")).read_bytes())
            for name in COMMON + LEAVES}


def install(directory: Path) -> None:
    """Run only at trusted installation. No model-specific olean is installed."""
    here = Path(__file__).resolve().parent
    source = here / "fixtures/publish.spock"
    body = source.read_bytes()
    graph = digest(encode([source.name, {source.name: body.decode()}, []]))
    exported = subprocess.check_output([directory / "surface_ast_dump", source.name],
                                       cwd=source.parent, env=dict(os.environ, VRAI_CAPTURE="1"))
    surface = decode(exported)
    require(surface["entry"] == source.name and surface["lowered"] == {"workers": None},
            "wrong production export")
    for leaf in LEAVES:
        require(not (directory / "modules" / (leaf + ".olean")).exists(), "cached verdict")
        shutil.copyfile(here / (ALIASES.get(leaf, leaf) + ".lean"), directory / (leaf + ".lean"))
    shutil.copyfile(here / "production.py", directory / "production.py")
    manifest = dict(source=digest(body), graph=graph, export=digest(encode(surface)),
                    templates=templates(directory), lean=digest(LEAN.read_bytes()))
    (directory / "production.json").write_bytes(encode(manifest))


def binding(directory: Path, q: dict) -> dict | None:
    if strategy(q) != "parametric" or q["domain"] != DOMAIN or selection(q) != "workers":
        return None
    manifest = decode((directory / "production.json").read_bytes())
    identity = q["identity"]
    if identity["graph"] != manifest["graph"]:
        return None
    require(digest(encode(q["surface"])) == manifest["export"], "wrong production export")
    require(templates(directory) == manifest["templates"], "stale production template")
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

    for leaf in LEAVES:
        result = run_leaf(work, leaf, module=True)
        phase["wall"] += result["wall"]
        phase["peak_bytes"] = max(phase["peak_bytes"], result["peak_bytes"])
