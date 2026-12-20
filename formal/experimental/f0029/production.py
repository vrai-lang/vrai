"""Experimental ElabSafe evidence for reviewed positive atom families."""

from dataclasses import dataclass
import os
from pathlib import Path
import shutil
import subprocess

from driver import LEAN, VERSION, decode, digest, encode, inventory, pins, require, selection, strategy

# Logical module names follow experimental-family-passes. Only the aliases
# differ between the installed sources and the fresh compilation directory.
PREFIX = """
FamilyPasses FamilyDispatcher FamilySetup FamilyInit FamilyActions FamilyChecked
FamilyRoute FamilyAnnotations FamilyArm FamilyGoal FamilyMapField
""".split()
SUFFIX = """
FamilyInstance FamilyComponents FamilySettings FamilyModelTr FamilyFullSettings
FamilyFullTr FamilyAcceptedFull FamilyFrontend FamilyOutcomeTransfer FamilyElabSafe
""".split()
RECORD = """
FamilyUpdate FamilyTestTr FamilyCondition FamilyValueTr FamilyTail FamilyTranslated
FamilyAgreement FamilyEffect FamilyInitialTr FamilyInitialOutcome FamilyRecordedBody
FamilyRecordedTr FamilyRecordedEval
""".split()
WORK_NAMES = {"DriverSelect": "InductionSelect", "RecordBase": "ParametricBase", "RecordStep": "ParametricStep"}


@dataclass(frozen=True)
class Family:
    source: str
    model: str
    carrier: str
    stem: str
    anchor: int
    invariants: tuple[str, ...]
    generated: tuple[str, ...]
    deadlock: bool
    induction: str
    leaves: list[str]
    aliases: dict[str, str]
    checker: str
    source_sha: str
    export_sha: str
    templates_sha: str
    checker_sha: str

    @property
    def entry(self) -> str:
        return Path(self.source).name

    def subject(self) -> dict:
        return dict(entry=self.entry, selection=self.model, carrier=self.carrier,
                    anchor=self.anchor, stem=self.stem, generated=len(self.generated),
                    deadlock=self.deadlock, invariants=[key.split("::") for key in self.invariants],
                    assumptions=[], inductive=[])

    def templates(self, directory: Path, *, compiled: bool = False) -> dict[str, str]:
        names = WORK_NAMES if compiled else self.aliases
        common = ["DriverSelect", "ParametricInput", self.induction + "Base",
                  self.induction + "Step", "DriverUniversal"]
        actual = {name: digest((directory / (names.get(name, name) + ".lean")).read_bytes())
                  for name in common + self.leaves}
        require(digest(encode(actual)) == self.templates_sha, "stale production template")
        require(digest((directory / (self.checker + ".lean")).read_bytes()) == self.checker_sha,
                "stale production endpoint checker")
        return actual

    def metadata(self, directory: Path) -> dict:
        # These reviewed sources are single UTF-8 units without import edges.
        body = (directory / self.entry).read_bytes()
        require(digest(body) == self.source_sha,
                f"inconsistent production source: expected reviewed {Path(self.entry).stem} fixture")
        return dict(source=self.source_sha, graph=digest(encode([self.entry, {self.entry: body.decode()}, []])),
                    export=self.export_sha, templates=self.templates(directory),
                    endpoint=self.checker, endpoint_sha256=self.checker_sha, lean=digest(LEAN.read_bytes()))

    def prove(self, work: Path, phase: dict) -> None:
        from driver import run_leaf

        for leaf in [*self.leaves, self.checker]:
            result = run_leaf(work, leaf, module=leaf != self.checker, source=self.aliases.get(leaf))
            phase["wall"] += result["wall"]
            phase["peak_bytes"] = max(phase["peak_bytes"], result["peak_bytes"])
        self.templates(work, compiled=True)


# SHA-256 pins come from the reviewed M4/M5 sources and the family gate at
# ec41e3544. The map keys are the logical module names in each receipt.
PUBLISH = Family(
    "fixtures/publish.spock", "workers", "Worker", "w", 2, ("State::recorded",), (), True,
    "Record", PREFIX + RECORD + SUFFIX + ["FamilyPublishSafe"],
    {"FamilyTail": "FamilyPublishStep", "FamilyInstance": "FamilyNoTypeCheck"}, "ProductionEndpoints",
    source_sha="02a05c013f4586af22f0a21f0ced8958cb4248bb5687340c4cf3f911bc79553d",
    export_sha="bb6f9cd265024feb9a906ef482ddc5e999f5b5edec54f1ed47cc7248671e270b",
    templates_sha="a6dfe1c7f6c62c3af2398ce9ba3d087b77758387ace3cd3a4ac2d7d60a3b4453",
    checker_sha="d4cc1598c954be50ee57c852501d44a0ebf27020025e3bccf7e5051453ed6dec",
)
TCOMMIT = Family(
    "../../../spock/specs/tcommit.spock", "three_rms", "RM", "r", 3, ("State::consistent",), (), False,
    "Parametric", PREFIX + """
    FamilyCommitInit FamilyCommitDispatch FamilyCommitWrites FamilyCommitHelpers
    FamilyCommitGuards FamilyTail FamilyTranslated FamilyCommitGoal FamilyCommitObservations
    """.split() + SUFFIX + ["FamilyCommitSafe"],
    {"FamilyTail": "FamilyCommitStep", "FamilyInstance": "FamilyCommitEval"}, "TcommitEndpoints",
    source_sha="24f339d4ea4cc69cc73d68e69d51a799c8ef520e22af381c583bfae10e08f831",
    export_sha="4535f85361fa4eee94dc7d26f432b7d2608626a2764984847cefa5065c62e71b",
    templates_sha="f9d9391e75981a2808a1a6c1eacd31bfea5cdaddeb4e20a262306199a7534993",
    checker_sha="13a5d2831eae20359d08191410f68145d7a178a99b6862e02184249ca3b306ce",
)
FAMILIES = {f.entry: f for f in (PUBLISH, TCOMMIT)}


def checked_manifest(directory: Path) -> dict:
    manifest = decode((directory / "production.json").read_bytes())
    require(set(manifest) == set(FAMILIES), "incomplete production families")
    for entry, family in FAMILIES.items():
        expected = family.metadata(directory)
        actual = manifest[entry]
        require(all(actual.get(k) == expected[k] for k in ("source", "graph")),
                "inconsistent production source or graph")
        require(encode(expected) == encode(actual), "stale production manifest")
    return manifest


def install(directory: Path) -> None:
    """Only reviewed inputs may be installed. Never install a compiled verdict."""
    here = Path(__file__).resolve().parent
    shutil.copyfile(here / "production.py", directory / "production.py")
    manifest = {}
    for entry, family in FAMILIES.items():
        shutil.copyfile(here / family.source, directory / entry)
        for leaf in [*family.leaves, family.checker]:
            require(not (directory / "modules" / (leaf + ".olean")).exists(), "cached verdict")
            name = family.aliases.get(leaf, leaf) + ".lean"
            shutil.copyfile(here / name, directory / name)
        manifest[entry] = family.metadata(directory)
        exported = subprocess.check_output([directory / "surface_ast_dump", entry],
                                           cwd=directory, env=dict(os.environ, VRAI_CAPTURE="1"))
        require(digest(encode(decode(exported))) == family.export_sha, "wrong production export")
    (directory / "production.json").write_bytes(encode(manifest))


def binding(directory: Path, q: dict) -> dict | None:
    manifest = checked_manifest(directory)
    entry = q["surface"]["entry"]
    family = FAMILIES.get(entry)
    if strategy(q) != "parametric" or family is None:
        return None
    identity = q["identity"]
    if (identity["graph"] != manifest[entry]["graph"] or selection(q) != family.model
            or q["domain"] != {"positive_atoms": {"carrier": family.carrier}}):
        return None
    require(digest(encode(q["surface"])) == family.export_sha, "wrong production export")
    inventory(q, family.subject())
    checker = digest(encode([digest((directory / "driver.py").read_bytes()),
                             digest((directory / "python").read_bytes()), pins()]))
    require(identity["tools"]["checker"] == checker, "stale production checker")
    return dict(schema="vrai.production-elab-safe/2", entry=entry, model=family.model,
                carrier=family.carrier, anchor=family.anchor, claim="every_positive_n",
                invariants=list(family.invariants), generated=list(family.generated),
                deadlock=family.deadlock, toolchain=VERSION, request=digest(encode(q)), **manifest[entry])
