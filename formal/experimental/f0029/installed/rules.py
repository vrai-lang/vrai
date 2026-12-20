"""Targeted #576 regressions against the installed admission survey."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from blind import check_installation, installation_lock, save
from challenge.development import run as check_instance
from challenge.survey import reading
from cohort_induction import installed_tools
from cohort_sources import git
from driver import PRODUCTION_ENDPOINT, PRODUCTION_LEAVES, STRUCTURAL_ENDPOINT, decode, digest, encode, require
from installed.admission import cases
from installed.admission_survey import capture, inventory, row_at
from installed.package import source
from installed.paired import cost, preflight, timed

FAILURES = {"set-clear": "FamilyActions", "init-set": "FamilyInit", "inequality": "DerivedMoves"}
REMOVED = {"set-clear": ("FamilyActions", "otherBodies"), "init-set": ("FamilyInit", "initChecked"),
           "inequality": ("DerivedTerms", "derivedStep")}
CABINET = Path(__file__).with_name("cabinet.spock")
MUTANTS = {
    "keep-seal": (b"seals: {}", b"seals: self.seals",
                  dict(invariant=dict(owner="State", member="intact", occurrence=0, slot=0)), 2),
    "blocked": (b"!= Open", b"== Open", "deadlock", 1),
}


def mutant(out: Path, key: str) -> Path:
    data = CABINET.read_bytes()
    old, new, _, _ = MUTANTS[key]
    require(data.count(old) == 1, "ambiguous model mutation")
    path = out / (key + ".spock")
    save(path, data.replace(old, new))
    return path


def preserved() -> dict[str, str]:
    prior = {r["probe"]: r["validated"].removeprefix("certified-")
             for r in inventory() if r["validated"].startswith("certified-")}
    require(len(prior) == 7 and list(prior.values()).count("production") == 6
            and prior["bounded"] == "structural", "changed successful cohort")
    return prior


def rejected(row: dict, key: str) -> None:
    require(row["exit"] == 150 and row["strategy"] == "parametric" and len(row["attempts"]) == 1
            and FAILURES[key] + " exit 1" in row["error"]
            and "unchecked proof or unapproved axiom for F0029.Induction.Run." + REMOVED[key][1] in row["error"]
            and all(k not in row for k in ("artifact", "evidence", "verification", "backing")),
            f"{key}: expected a kernel rejection without fallback or certificate")


def baseline(survey: Path) -> dict:
    pins = (survey / "tools.json").read_bytes()
    require(digest(pins) == "0781b70349292cd76c44d46ff63ca7c8bc51caf839b6bba864d8b39d99317248",
            "wrong admission baseline")
    tools = decode(pins)["production"]
    hashes = cases()
    for key, leaf in FAILURES.items():
        before = reading(survey, key, {"sha256": hashes[key]}, tools)
        require(before == ("evidence_failure", leaf + " exit 1", 150), f"{key}: wrong failure {before}")
        rejected(row_at(survey / key, survey / key / "source" / (key + ".spock")), key)
    for key, backing in preserved().items():
        endpoint = PRODUCTION_ENDPOINT if backing == "production" else STRUCTURAL_ENDPOINT
        require(reading(survey, key, {"sha256": hashes[key]}, tools) ==
                ("certified-" + backing, endpoint, 0), f"{key}: wrong baseline certificate")
    for leaf in PRODUCTION_LEAVES:
        path = survey / "production/proof-only/production" / (leaf + ".lean")
        require(path.read_bytes() == source(leaf, original=True), f"changed original {leaf}")
        source(leaf)  # Check the new pins even in an offline baseline check.
    print("PASS admission failures, inputs and original/repaired template pins", flush=True)
    return tools


def omit_rules(driver: Path, out: Path) -> None:
    """In each private copy, withdraw exactly one rule on the identical canonical input."""
    for key, (leaf, _) in REMOVED.items():
        path = out / "sources" / key / (key + ".spock")
        good = row_at(out / key, path)
        work = out / ("without-" + key)
        work.mkdir()
        with TemporaryDirectory(dir=out) as tmp:
            broken = Path(tmp) / "production"
            shutil.copytree(driver, broken, symlinks=True)
            before = installed_tools(broken)
            target = broken / "proof-only/production" / (leaf + ".lean")
            require(not target.is_symlink() and target.read_bytes() == source(leaf), "wrong mutation target")
            target.write_bytes(source(leaf, original=True))
            pins = installed_tools(broken)
            require(pins["checker"] != before["checker"], "unbound rule mutation")
            save(work / "tools.json", encode(pins))
            bad = capture(broken, path, work)
            rejected(bad, key)
            require(installed_tools(broken) == pins and
                    bad["attempts"][0]["settings"] == good["attempts"][0]["settings"],
                    f"{key}: verifier or request changed")
    print("PASS three withdrawn rules rejected without certificates or fallback", flush=True)


def cabinet(driver: Path, tools: dict, out: Path) -> dict:
    preflight()
    data = CABINET.read_bytes()
    require(digest(data) == "2456c9b1bdb4006b0af64fd673ff2cdea07c5abef8ee20d6aff555680d516669",
            "changed combined example")
    path = out / "sources" / CABINET.name
    save(path, data)
    row = timed(driver, tools, out / "cabinet", path, "cabinet", "Drawer")
    scope = dict(entry=path.name, selection="cabinet", carrier="Drawer", stem="d", anchor=3,
                 deadlock=True, generated=0, assumptions=[], inductive=[], invariants=[["State", "intact"]])
    require(row["exit"] == 0 and row["evidence"]["conclusion"]["status"] == "safe"
            and row["verification"][-1]["backing"] == "production"
            and row["artifact"]["required_endpoint"] == PRODUCTION_ENDPOINT
            and encode(row["artifact"]["subject"]) == encode(scope), "wrong cabinet certificate")
    for key, (_, _, reason, length) in MUTANTS.items():
        preflight()
        failed = check_instance(driver, tools, out / key, mutant(path.parent, key), "cabinet", None, None)
        failure = failed["artifact"]["evidence"]["failure"]
        require(failed["exit"] == 1 and encode(failure["reason"]) == encode(reason)
                and len(failure["trace"]) == length, f"{key}: wrong violation")
    return cost(out / "cabinet", row)


def run(survey: Path, out: Path, prior: dict, scope: str) -> None:
    driver = out / "production"
    revision = git("rev-parse", "HEAD").decode().strip()
    lock = installation_lock(driver, revision, revision)
    save(out / "installation.json", encode(lock))
    tools = lock["tools"]
    require(installed_tools(survey / "production") == prior and
            all(tools[k] == prior[k] for k in ("spock", "exporter")), "changed baseline tools")
    for leaf in PRODUCTION_LEAVES:
        path = driver / "proof-only/production" / (leaf + ".lean")
        require(path.read_bytes() == source(leaf), f"wrong installed {leaf}")

    hashes = cases()
    results = {}
    previous = preserved() if scope == "accept" else {}
    for key in [*FAILURES, *previous]:
        preflight()
        path = out / "sources" / key / (key + ".spock")
        path.parent.mkdir(parents=True)
        data = (survey / key / "source" / path.name).read_bytes()
        require(save(path, data) == hashes[key], f"{key}: changed input")
        row = timed(driver, tools, out / key, path, "sample", "Actor")
        backing = previous.get(key, "production")
        endpoint = PRODUCTION_ENDPOINT if backing == "production" else STRUCTURAL_ENDPOINT
        require(row["exit"] == 0 and row["evidence"]["conclusion"]["status"] == "safe"
                and row["verification"][-1]["backing"] == backing
                and row["artifact"]["required_endpoint"] == endpoint, f"{key}: missing {backing} safety")
        if key in previous:
            old = row_at(survey / key, survey / key / "source" / path.name)
            require(encode(row["artifact"]) == encode(old["artifact"]) and
                    encode(row["evidence"]["conclusion"]) == encode(old["evidence"]["conclusion"]),
                    f"{key}: changed certified subject or conclusion")
        results[key] = cost(out / key, row)
    if scope == "accept":
        results["cabinet"] = cabinet(driver, tools, out)
        omit_rules(driver, out)
        print("PASS seven preserved, cabinet production-backed and both violations checked")
    check_installation(driver, lock)
    save(out / "costs.json", encode(results))
    print("PASS three new production-backed certificates", out, flush=True)


if __name__ == "__main__":
    require(len(sys.argv) == 2 or (len(sys.argv) == 4 and sys.argv[3] in ("three", "accept")),
            "expected survey [out three|accept]")
    root = Path(sys.argv[1])
    previous = baseline(root)
    if len(sys.argv) == 4:
        run(root, Path(sys.argv[2]), previous, sys.argv[3])
