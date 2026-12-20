"""Probe the nine production boundaries and neighboring structural routes."""
import csv
from pathlib import Path
import subprocess
import sys

import driver
from driver import decode, digest, encode, require

GAPS = {
    "tuple": "tuple-valued state fields",
    "no-list": "an explicit invariant list is required",
    "free-fn": "free functions",
    "two-arguments": "dispatch calls with multiple arguments",
    "init-not-first": "the initializer must be the first method",
    "plain-int": "unbounded Int state fields",
    "actor-dispatch": "next must have an outer list of alternatives",
    "global-dispatch": "next must have an outer list of alternatives",
    "tree-dispatch": "nested lists of alternatives",
}
PRE_ATTEMPT = {"actor-label", "quantified-depth"}
DEFECTS = {"set-empty", "exists", "set-subset"}
TABLE = Path(__file__).resolve().parents[1] / "challenge/GrammarResults.tsv"


def cases() -> dict[str, str]:
    with TABLE.open(newline="") as stream:
        return {r["probe"]: r["source_sha256"] for r in csv.DictReader(stream, delimiter="\t")
                if (r["exit"] in ("0", "150") and r["probe"] not in PRE_ATTEMPT)
                or r["probe"] == "initial-false"}


def direct_dispatch(data: bytes) -> bytes:
    original = b"any { any x: Actor { self.mark(x) }, self.stay() }"
    require(data.count(original) == 1, "unexpected dispatcher")
    return data.replace(original, b"self.stay()")


def prepare(work: Path, installation: Path, survey: Path) -> None:
    dump = installation / "proof-only/surface_ast_dump"
    inputs = {}
    for key, sha in cases().items():
        entry = key + ".spock"
        data = (survey / key / "source" / entry).read_bytes()
        require(digest(data) == sha, f"changed development source {key}")
        inputs[key] = data
    require(len(inputs) == 36 and DEFECTS <= inputs.keys(), "incomplete development controls")
    # Cross the dispatch boundary with two different endpoint policies and
    # with a false initial observation. Only private copies change.
    for key in ("bounded", "initial-false"):
        inputs[key + "-global"] = direct_dispatch(inputs[key])
    graphs = {}
    for key, data in inputs.items():
        entry = key + ".spock"
        folder = work / key
        folder.mkdir()
        (folder / entry).write_bytes(data)
        graphs[key] = decode(subprocess.check_output([dump, entry], cwd=folder))
    (work / "cases.json").write_bytes(encode(graphs))
    (work / "surface.json").write_bytes(encode(graphs["reference"]))
    (work / "selection").write_text("sample")
    (work / "family").write_text("Actor")


def check(work: Path) -> None:
    rows = decode((work / "readings.json").read_bytes())
    candidate = {"outcome": "candidate"}
    bounded = rows.pop("bounded-global")
    mixed = rows.pop("initial-false-global")
    require(rows.keys() == cases().keys() and decode((work / "proposal.json").read_bytes())
            == candidate, "missing probes or changed reference")
    initial = rows.pop("initial-false")
    require(initial == dict(outcome="inconclusive", reason="initialization: start[0] slot 0 "
                            "invariants[0] State::valid is false")
            and driver.admission(mixed, production=False) == initial,
            "lost structural initialization diagnosis")
    require(driver.admission(mixed, production=True) == dict(
        outcome="unsupported", reason="production proof capability: " + GAPS["global-dispatch"]),
        "initial failure masked unsupported production dispatch")
    for name, reason in GAPS.items():
        row = rows[name]
        require(row.get("production_gap", {}).get("reason") == reason,
                f"{name}: expected production capability gap {reason}, got {row}")
        require(driver.admission(row, production=True) == {
            "outcome": "unsupported", "reason": "production proof capability: " + reason},
            f"{name}: production profile admitted unsupported shape")
        require(driver.admission(row, production=False) == candidate,
                f"{name}: structural profile refused")
    for name in rows.keys() - GAPS.keys():
        require(rows[name] == candidate, f"{name}: masked defect or rejected certificate")
    require(bounded["production_gap"] == dict(reason=GAPS["global-dispatch"], deadlock=True,
                                              generated=1, assumptions=[])
            and driver.admission(bounded, production=True) == candidate,
            "generated predicate lost structural route")
    for change in (dict(deadlock=False), dict(assumptions=["a"])):
        gap = rows["tuple"]["production_gap"] | change
        require(driver.admission(dict(candidate, production_gap=gap), production=True) == candidate,
                f"structural policy refused {change}")
    for change in (dict(outcome="inconclusive"), dict(production_gap={"reason": "invalid"})):
        try:
            driver.admission(rows["tuple"] | change, production=True)
        except ValueError as error:
            if str(error) != "malformed production capability":
                raise
        else:
            raise ValueError("malformed probe became an admission decision")
    print("PASS 9 production refusals, 7 positives and 19 remaining failures admitted,"
          " 3 structural policies, mixed initialization precedence, 2 malformed probes rejected")


if __name__ == "__main__":
    action = {"prepare": prepare, "check": check}[sys.argv[1]]
    action(*(Path(arg).resolve(strict=True) for arg in sys.argv[2:]))
