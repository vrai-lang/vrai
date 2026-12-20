"""Assemble the experimental production add-on with pinned #576 derivations."""
from pathlib import Path
import shutil
import sys

from cohort_sources import git
from driver import PRODUCTION_LEAVES, require

ORIGINAL = "60b8c60a1c5709f8e73b012c85ee3cd5c0345c36"
FROZEN = "5e04d469016ae93f768a80341a72bff8b3eb4c35"
REPAIRED = {"FamilyActions", "FamilyInit", "DerivedTerms"}
ROOT = Path(__file__).resolve().parents[1]


def source(leaf: str, *, original: bool = False) -> bytes:
    if leaf == "ProductionAudit":
        return (ROOT / "installed/ProductionAudit.lean").read_bytes()
    if leaf == "FamilyGoals":
        # The import shim emitted by realized/justfile _source.
        return b"import DerivedRanges\n"
    folder = ("bridge" if leaf.startswith("Receipt") else
              "realized" if leaf.startswith("Derived") or leaf == "RecordedProgram" else "")
    path = Path(folder) / (leaf + ".lean")
    data = (ROOT / path).read_bytes()
    location = f"formal/experimental/f0029/{path}"
    previous = git("show", f"{ORIGINAL}:{location}")
    if original:
        return previous
    require(data == git("show", f"{FROZEN}:{location}") and (data != previous) == (leaf in REPAIRED),
            f"changed frozen production template {path}")
    return data


def assemble(directory: Path, shared: Path, audit: Path) -> None:
    modules = directory / "modules"
    require((modules / "RecordGenerator.olean").is_file() and
            (shared / "Pipeline/Surface/Verify.olean").is_file() and
            (shared / "FamilyTableControls.olean").is_file(), "incomplete production dependencies")
    templates = directory / "production"
    templates.mkdir(mode=0o700)
    for leaf in PRODUCTION_LEAVES:
        require(not (modules / f"{leaf}.olean").exists(), f"prebuilt proof {leaf}")
        with (templates / f"{leaf}.lean").open("xb") as stream:
            stream.write(source(leaf))
    # Keep the structural installation's modules first. Add only missing
    # dependencies and never import a cached per-request proof.
    for path in shared.rglob("*.olean"):
        rel = path.relative_to(shared)
        target = modules / rel
        if target.exists() or path.stem in PRODUCTION_LEAVES:
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    shutil.copyfile(audit / "StatementAudit.olean", modules / "StatementAudit.olean")


if __name__ == "__main__":
    assemble(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
