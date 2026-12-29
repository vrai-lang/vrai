"""Check both full-literal spellings against the locked handler pair's duties."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile

# The shared corpus validator uses assertions. Stop before building or collecting.
if not __debug__:
    raise SystemExit("handler literal checks require assertions")

from candidate_checks import composition, ordinary
from expansion import CANDIDATES, SOURCES, fixture
from inventory import require
from receipt_checks import composed_invariant
import run
from validate import CORPUS


SOURCE = fixture("last/handler")
UPDATE = b"State { ..self, counter, last }"
FORMS = (b"State { counter, last }", b"State { last, counter }")
MODELS = {
    f"{stem}_{suffix}": (key, suffix == "bad")
    for stem, key in (("binding", "handler.binding"), ("receiver", "TypeExprKind.AnyTrait"))
    for suffix in ("ok", "bad")
}


def validate(case: dict, entry: str, model: str, seen: set[str]) -> str:
    key, broken = MODELS[model]
    require(CANDIDATES[key].duty == "State::small", "changed invariant")
    ordinary(key, case, broken)
    expected = composition(key, entry, model, broken)
    composed_invariant(case, entry, model, broken, expected)
    request = case["answer"][1]["result"]["receipt"]["request"]
    require(request != "0" * 64 and request not in seen, "empty or reused request")
    return request


def mutations(case: dict, entry: str, model: str, other: str, seen: set[str]) -> None:
    def reject(changed: dict, reason: str) -> None:
        try:
            validate(changed, entry, model, seen)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"{model}: accepted {reason}")

    # Compose reports the handler and setting origins alongside the receipt.
    changed = deepcopy(case)
    handler = changed["answer"][1]["result"]["handlers"][0]
    handler["handler"] = "Double" if handler["handler"] == "Cell" else "Cell"
    reject(changed, "wrong composition")

    if model != "binding_ok":
        changed = deepcopy(case)
        origins = changed["answer"][1]["result"]["imports"]["origins"]
        # Attribute the inherited invariant to the child.
        origins[3]["entry"]["model"] = model
        reject(changed, "wrong composition")

    changed = deepcopy(case)
    changed["answer"][1]["result"]["receipt"]["request"] = other
    reject(changed, "attempt for another request")
    for attempt in changed["attempts"]:
        attempt["request"] = other
    reject(changed, "empty or reused request")


def controls(root: Path) -> None:
    source = Path(SOURCE).read_bytes()
    require(sha256(source).hexdigest() == SOURCES[SOURCE], "changed handler fixture")
    require(source.count(UPDATE) == 1, "expected exactly one tick update")

    # As in last/probe.py, keep cold linker diagnostics out of run.collect.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    cases = {}
    requests = {}
    for form, literal in enumerate(FORMS):
        directory = root / str(form)
        directory.mkdir()
        path = directory / "handler.spock"
        path.write_bytes(source.replace(UPDATE, literal, 1))
        entry = str(path.relative_to(Path.cwd()))
        print(entry, literal.decode(), run.digest(entry), flush=True)
        for model in MODELS:
            log = directory / f"{model}.jsonl"
            os.environ["SPOCK_SOURCE_COSTS"] = str(log)
            case = run.collect(entry, model, log)
            print(json.dumps(case), flush=True)
            requests[form, model] = validate(case, entry, model, set(requests.values()))
            cases[form, model] = entry, case

    for (form, model), (entry, case) in cases.items():
        others = set(requests.values()) - {requests[form, model]}
        mutations(case, entry, model, requests[1 - form, model], others)
    print("Passed both literal orders, 8 audited results, 8 handler, 6 owner and 16 stale request controls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        controls(Path(tmp).resolve())
