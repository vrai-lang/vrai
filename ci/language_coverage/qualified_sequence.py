"""Supplemental qualified callbacks. The matrix keeps its anonymous composition pairs."""
import os
from pathlib import Path
import sys
import tempfile

from cases import HERE
from expansion import PAIRS
from inventory import require
import run

sys.path.insert(0, str(PAIRS / "middle"))
try:
    from receipt_checks import exact, invariant
finally:
    sys.path.pop(0)


ENTRY = str(HERE / "sequence_functions.spock")
SOURCE = "e144da7f676c4a1192acaaa30112856a648bc36d524ccbaac5738aa08283d4db"
BINDINGS = {
    f"{name}_{suffix}": (name, suffix == "bad")
    for name in ("small_entries", "has_small", "increment_entries")
    for suffix in ("ok", "bad")
}


def check(cases: dict) -> None:
    require(run.digest(ENTRY) == SOURCE, "changed qualified callbacks")
    require(cases.keys() == BINDINGS.keys(), "missing or unexpected model")
    requests = set()
    for model, (name, broken) in BINDINGS.items():
        case = cases[model]
        code, stock = case["stock"]
        outcome = dict(kind="invariant", name="State::" + name) if broken else dict(kind="ok")
        exact([code, stock["outcome"], stock["unchecked"]], [int(broken), outcome, []],
              f"{model}: wrong ordinary verdict")
        trace = [dict(action=None, args=[], state=dict(n=0)),
                 dict(action="State::jump", args=[], state=dict(n=2))] if broken else []
        exact(stock["trace"], trace, f"{model}: wrong ordinary trace")
        require(stock.get("back_to") is None, f"{model}: unexpected loop")

        # The checked failure names a slot. The ordinary trace identifies the
        # predicate and states independently on the same single-invariant model.
        invariant(case, ENTRY, model, name, broken)
        # invariant requires positive counts on the final verdict. A retry may
        # stop before either process runs.
        for attempt in case["attempts"][:-1]:
            for key in ("audit", "replay"):
                count = attempt.get(key)
                require(type(count) is int and count >= 0, f"{model}: invalid {key} process count")
        request = case["answer"][1]["result"]["receipt"]["request"]
        require(request != "0" * 64, f"{model}: empty request")
        require(request not in requests, f"{model}: reused request")
        requests.add(request)


def controls() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        previous = os.environ.get("SPOCK_SOURCE_COSTS")
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        try:
            cases = {model: run.collect(ENTRY, model, log) for model in BINDINGS}
        finally:
            if previous is None:
                del os.environ["SPOCK_SOURCE_COSTS"]
            else:
                os.environ["SPOCK_SOURCE_COSTS"] = previous
    check(cases)


if __name__ == "__main__":
    controls()
