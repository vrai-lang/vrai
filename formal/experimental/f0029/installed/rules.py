"""Targeted #576 regressions against the installed admission survey."""
from pathlib import Path
import sys

from blind import check_installation, installation_lock, save
from challenge.survey import reading
from cohort_induction import installed_tools
from cohort_sources import git
from driver import PRODUCTION_ENDPOINT, PRODUCTION_LEAVES, decode, digest, encode, require
from installed.admission import cases
from installed.package import source
from installed.paired import cost, preflight, timed

FAILURES = {"set-clear": "FamilyActions", "init-set": "FamilyInit", "inequality": "DerivedMoves"}


def baseline(survey: Path) -> dict:
    pins = (survey / "tools.json").read_bytes()
    require(digest(pins) == "0781b70349292cd76c44d46ff63ca7c8bc51caf839b6bba864d8b39d99317248",
            "wrong admission baseline")
    tools = decode(pins)["production"]
    hashes = cases()
    for key, leaf in FAILURES.items():
        before = reading(survey, key, {"sha256": hashes[key]}, tools)
        require(before == ("evidence_failure", leaf + " exit 1", 150), f"{key}: wrong failure {before}")
    for leaf in PRODUCTION_LEAVES:
        path = survey / "production/proof-only/production" / (leaf + ".lean")
        require(path.read_bytes() == source(leaf, original=True), f"changed original {leaf}")
        source(leaf)  # Check the new pins even in an offline baseline check.
    print("PASS admission failures, inputs and original/repaired template pins", flush=True)
    return tools


def run(survey: Path, out: Path, prior: dict) -> None:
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
    for key in FAILURES:
        preflight()
        path = out / "sources" / key / (key + ".spock")
        path.parent.mkdir(parents=True)
        data = (survey / key / "source" / path.name).read_bytes()
        require(save(path, data) == hashes[key], f"{key}: changed input")
        row = timed(driver, tools, out / key, path, "sample", "Actor")
        require(row["exit"] == 0 and row["evidence"]["conclusion"]["status"] == "safe"
                and row["verification"][-1]["backing"] == "production"
                and row["artifact"]["required_endpoint"] == PRODUCTION_ENDPOINT,
                f"{key}: missing production safety")
        results[key] = cost(out / key, row)
    check_installation(driver, lock)
    save(out / "costs.json", encode(results))
    print("PASS three new production-backed certificates", out, flush=True)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    previous = baseline(root)
    if len(sys.argv) == 3:
        run(root, Path(sys.argv[2]), previous)
