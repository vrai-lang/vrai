"""Check qualified sequence callbacks once, then challenge the captured evidence."""
from copy import deepcopy
from itertools import combinations
import json
import os
from pathlib import Path
import tempfile
from unittest.mock import patch

from inventory import require
import qualified_sequence
import run
from validate import CORPUS


def rejected(cases: dict, change: str, reason: str) -> None:
    try:
        qualified_sequence.check(cases)
    except ValueError as error:
        require(str(error) == reason, f"{change}: unexpected rejection: {error}")
        print(f"rejected {change}: {reason}")
    else:
        raise ValueError(f"accepted {change}")


def controls(cases: dict) -> None:
    for model, (_, broken) in qualified_sequence.BINDINGS.items():
        changed = deepcopy(cases)
        changed[model]["attempts"].pop()
        rejected(changed, f"{model} missing final audit", "audit mismatch")

        if broken:
            changed = deepcopy(cases)
            changed[model]["stock"][1]["trace"][1]["state"]["n"] = 1
            rejected(changed, f"{model} jump to 1", f"{model}: wrong ordinary trace")

            changed = deepcopy(cases)
            changed[model]["answer"][1]["result"]["failure"]["predicateFalse"]["slot"] = 1
            rejected(changed, f"{model} slot 1", "wrong failure")

    # Keep verdicts and audit logs in place. Only the receipt changes hands.
    for left, right in combinations(cases, 2):
        if qualified_sequence.BINDINGS[left][1] != qualified_sequence.BINDINGS[right][1]:
            continue
        changed = deepcopy(cases)
        a, b = (changed[key]["answer"][1]["result"] for key in (left, right))
        a["receipt"], b["receipt"] = b["receipt"], a["receipt"]
        rejected(changed, f"{left}/{right} receipt swap", "attempt for another request")


def main() -> None:
    # As in language_pairs/last, build discovery tools before strict stderr checks.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    cases = {}
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        with patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
            for model in qualified_sequence.BINDINGS:
                case = run.collect(qualified_sequence.ENTRY, model, log)
                cases[model] = case
                result = case["answer"][1]["result"]
                print(model, json.dumps(case, sort_keys=True), flush=True)
                require(result["status"] != "unverified", (model, result))

    qualified_sequence.check(cases)
    statuses = [case["answer"][1]["result"]["status"] for case in cases.values()]
    require(sorted(statuses) == ["refuted"] * 3 + ["verified-full"] * 3, statuses)
    controls(cases)
    print("6/6 unique audited requests: 3 Full, 3 invariant refutations at State::jump 0 -> 2")


if __name__ == "__main__":
    main()
