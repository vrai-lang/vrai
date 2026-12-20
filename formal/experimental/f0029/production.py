"""Experimental ElabSafe evidence for reviewed positive atom families."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from driver import LEAN, VERSION, decode, digest, encode, inventory, pins, require, selection, strategy

# Logical module names follow experimental-family-passes. Only the aliases
# differ between the installed sources and the fresh compilation directory.
PREFIX = """
FamilyPasses FamilyDispatcher FamilySetup FamilyInit FamilyActions FamilyChecked
FamilyRoute FamilyAnnotations FamilyArm FamilyGoal FamilyMapField
""".split()
SUFFIX = """
FamilyInstance FamilyChecks FamilyComponents FamilySettings FamilyModelTr FamilyFullSettings
FamilyFullTr FamilyAcceptedFull FamilyFrontend FamilyOutcomeTransfer FamilySlots FamilyElabSafe
""".split()
RECORD = """
FamilyUpdate FamilyColumn FamilyTestTr FamilyCondition FamilyValueTr FamilyTail FamilyTranslated
FamilyAgreement FamilyInitialTr FamilyInitialOutcome FamilyRecordedBody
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


# SHA-256 pins come from the reviewed M4–M6 sources and the family gate at
# 0af97cf6b. The map keys are the logical module names in each receipt.
PUBLISH = Family(
    "fixtures/publish.spock", "workers", "Worker", "w", 2, ("State::recorded",), (), True,
    "Record", PREFIX + RECORD + ["FamilyPairRanges"] + SUFFIX + ["FamilyPublishSafe"],
    {"FamilyTail": "FamilyPublishStep", "FamilyInstance": "FamilyNoTypeCheck",
     "FamilyColumn": "FamilySetColumn", "FamilyChecks": "FamilyAbsent"}, "ProductionEndpoints",
    source_sha="02a05c013f4586af22f0a21f0ced8958cb4248bb5687340c4cf3f911bc79553d",
    export_sha="bb6f9cd265024feb9a906ef482ddc5e999f5b5edec54f1ed47cc7248671e270b",
    templates_sha="769362477abde00926246a28c2739533d101ff9534406e64e7a8922b1d129ae9",
    checker_sha="d6e761c97e7e9190488a526f1a68806403f8887b8fc79597eff00e461f2a731c",
)
TCOMMIT = Family(
    "../../../spock/specs/tcommit.spock", "three_rms", "RM", "r", 3, ("State::consistent",), (), False,
    "Parametric", PREFIX + """
    FamilyCommitInit FamilyCommitDispatch FamilyCommitWrites FamilyCommitHelpers
    FamilyCommitGuards FamilyTail FamilyTranslated FamilyCommitGoal FamilyCommitObservations
    """.split() + SUFFIX + ["FamilyCommitSafe"],
    {"FamilyTail": "FamilyCommitStep", "FamilyInstance": "FamilyCommitEval",
     "FamilyChecks": "FamilyAbsent"}, "TcommitEndpoints",
    source_sha="24f339d4ea4cc69cc73d68e69d51a799c8ef520e22af381c583bfae10e08f831",
    export_sha="4535f85361fa4eee94dc7d26f432b7d2608626a2764984847cefa5065c62e71b",
    templates_sha="7dd5a2ea24324046fe7a9a4271262c00e5f1c7720aa4201af4d554d4999ec972",
    checker_sha="1eb9b7d4719d102045295e8874cb97a4f58e884d7b39aca606329abbc9ee7812",
)
BOUNDED = Family(
    "fixtures/bounded_publish.spock", "workers", "Worker", "w", 2, ("State::recorded",),
    ("(declared types)",), True,
    "Record", PREFIX + ["FamilyBoundLookups"] + RECORD + SUFFIX + ["FamilyStampSafe"],
    {"FamilyTail": "FamilyPublishStep", "FamilyInstance": "FamilyPairRanges",
     "FamilyColumn": "FamilyStampColumn", "FamilyChecks": "FamilyStampRange"}, "BoundedEndpoints",
    source_sha="111c1937b8db87d75d499bd4c5562fc16a38370560569ebc10b73b7f54117935",
    export_sha="fde4f055b4136032679dd4c2cb481c3e30755098b1e58753d53bc0dbcf9d464b",
    templates_sha="496704df297a3537530a51a4596d23837eb17a02ac4f2f4e63436f4cd34abef0",
    checker_sha="c8d06cb15292282e084eea3c6b23818e30f9adf70dba15c67d64a1015d561d42",
)
FAMILIES = {f.entry: f for f in (PUBLISH, TCOMMIT, BOUNDED)}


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


def check_saved_settings(installation: Path, source: Path, q: dict) -> None:
    """Rebuild proof.rs's first-attempt settings without trusting the saved run."""
    family = FAMILIES[source.name]
    require(digest(source.read_bytes()) == family.source_sha and
            digest(encode(q["surface"])) == family.export_sha, "wrong production input")
    # The live Rust CLI binds the absolute entry path in Program.files. Only
    # the replay caller has that path. The proof packet contains no file path.
    with TemporaryDirectory(dir="/private/tmp") as tmp:
        ir = Path(tmp) / "program.json"
        subprocess.run([installation / "spock", "check", source.resolve(strict=True),
                        "--model", family.model, "--no-cache", "--ir-json", ir],
                       check=True, capture_output=True)
        program = decode(ir.read_bytes())
    model = dict(entry=family.entry, binding=dict(model=family.model, bindings={}))
    requests = []
    for position, index in enumerate(program["model"]["invariants"]):
        fn = program["fns"][index]
        site = dict(fn["span"], file=family.entry)
        key = dict(kind="invariant", model=model, name=fn["name"], occurrence=position,
                   origin=dict(setting=dict(position=position, site=site)), specialization=[])
        requests.append(dict(key=key, resolution="resolved"))
    mandatory = ["initialization", "type_checks"]
    if program["model"]["deadlock"]:
        mandatory.append("deadlock")
    inputs = dict(domain=dict(positive_atoms=dict(carrier=family.carrier)),
                  limits=dict(states=None, memory_mib=16384, threads=1),
                  requests=requests, mandatory=mandatory)
    settings = dict(policy="proof_only", requested="auto", selected="parametric",
                    program=program, surface=q["surface"], witness=None, refusal=None,
                    attempt=1, retry_budget=None, **inputs)
    # serde_json emits compact UTF-8, including non-ASCII source paths.
    expected = digest(json.dumps(settings, sort_keys=True, ensure_ascii=False, allow_nan=False,
                                 separators=(",", ":")).encode())
    require(q["identity"]["settings"] == expected and
            encode({k: q[k] for k in inputs}) == encode(inputs), "wrong production settings")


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
