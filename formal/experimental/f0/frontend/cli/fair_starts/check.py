"""Compare ordinary and audited bounded fair reachability from two starts (F0030)."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

CLI = Path(__file__).resolve().parents[1]
ROOT = CLI.parents[4]
sys.path[:0] = [str(CLI), str(ROOT / "ci/language_coverage")]
from cases import BIN, FLAGS
from inventory import require
from probe_attempts import check_attempts
from smoke import PROFILE

SOURCE = CLI.parent / "v11_branch/symbolic/controls.spock"
MODEL = "partial"
TARGET = "State::in_time"
AT = dict(position=3, index=0)
SETTINGS = [["fairness", 2], ["properties", 3]]
ORDERS = [(0, 2), (2, 0), (0, 1), (1, 0)]


def unique(fields: list) -> dict:
    require(len(fields) == len(dict(fields)), "duplicate JSON field")
    return dict(fields)


def exact(actual, expected, label: str) -> None:
    # In particular, True is not the horizon 1.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), label)


def fixture(original: str, order: tuple[int, int]) -> str:
    # As in exercises/fair_reach.py, remove only the unrelated queue edge.
    edge = "self.go(2), self.go(4)"
    mixed = "action mixed() -> State { any { State::start(), State { mode: 1, delay: 0 } } }"
    require(original.count(edge) == original.count(mixed) == 1, "controls changed")
    starts = ["State::start()" if n == 0 else f"State {{ mode: {n}, delay: 0 }}" for n in order]
    replacement = "action mixed() -> State { any { " + ", ".join(starts) + " } }"
    return original.replace(edge, "self.go(2)").replace(mixed, replacement)


def proof(holds: bool) -> dict:
    return dict(property=AT, bound=dict(within=1), strong=[False, True], settings=SETTINGS, holds=holds)


def ordinary(row: dict, code: int, entry: Path, holds: bool) -> None:
    require(row["spec"] == str(entry) and row["model"] == MODEL, "wrong ordinary request")
    require(row["unchecked"] == [] and not {"back_to", "back_step"} & row.keys(), "incomplete ordinary check")
    start = dict(action=None, args=[], state=dict(mode=2 if holds else 1, delay=0))
    if holds:
        # Spock displays only the shortest example. The other start needs one change.
        require(code == 0 and row["outcome"] == dict(kind="ok") and row["trace"] == [], "expected success")
        exact(row["witnesses"], [dict(name=TARGET, kind="fair_reachability", trace=[start])], "wrong hit")
    else:
        require(code == 1 and row["outcome"] == dict(kind="property", name=TARGET), "expected violation")
        require(row["trace_kind"] == "branching_prefix" and "witnesses" not in row, "wrong diagnosis")
        exact(row["trace"], [start], "wrong trapped initial state")


def collect(home: Path, entry: Path, holds: bool) -> tuple[str, dict, list]:
    command = [ROOT / BIN, "check", entry, "--model", MODEL]
    stock = subprocess.run([*command, "--json", "--no-cache"], stdout=subprocess.PIPE, cwd=ROOT)
    print(entry.stem, "ordinary", stock.returncode, stock.stdout.decode().strip())
    raw = entry.with_suffix(".request")
    log = entry.with_suffix(".jsonl")
    log.touch(exist_ok=False)
    env = dict(os.environ, HOME=str(home), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
               PATH=str(home) + os.pathsep + os.environ["PATH"], ORIGINAL_PATH=os.environ["PATH"],
               REQUEST_PATH=str(raw), ORIGINAL_PYTHON=sys.executable, SPOCK_SOURCE_COSTS=str(log))
    run = subprocess.run([*command, *FLAGS], stdout=subprocess.PIPE, cwd=ROOT, env=env)
    print(entry.stem, "experimental", run.returncode, run.stdout.decode().strip())
    attempts = [json.loads(line, object_pairs_hook=unique) for line in log.read_bytes().splitlines()]
    print(entry.stem, "attempts", attempts)
    ordinary(json.loads(stock.stdout, object_pairs_hook=unique), stock.returncode, entry, holds)
    record = json.loads(run.stdout, object_pairs_hook=unique)
    result = record.pop("result")
    exact(record, dict(model=MODEL, experimental=True, unsigned=True, profile=PROFILE), "wrong envelope")
    exits = {"verified-full": 0, "verified-projected": 0, "refuted": 1, "unverified": 15}
    require(run.returncode == exits.get(result["status"]), "wrong certificate exit")
    if result["status"] == "unverified":
        raise ValueError(f"{'positive driver gap' if holds else 'unverified'}: {result['reason']}")
    sent = raw.read_bytes()
    request = json.loads(sent, object_pairs_hook=unique)
    graph = request["graph"]
    require(graph["entry"] == str(entry) and [f["path"] for f in graph["files"]] == [str(entry)],
            "wrong source graph")
    require(request["consent"] is True and request["hint"] is None and request["model"] == MODEL,
            "wrong model or options")
    exact(request["fair_reach"], proof(holds), "wrong fair question or engine answer")
    digest = sha256(sent).hexdigest()
    print(entry.stem, "request", digest, request["fair_reach"])
    return digest, result, attempts


def verdict(request: str, result: dict, attempts: list, holds: bool) -> str:
    receipt = result["receipt"]
    require(receipt["request"] == request, "wrong receipt request")
    require(attempts and all(a["request"] == request and a["model"] == MODEL for a in attempts),
            "wrong audit request")
    first = attempts[0]
    require(first["route"] == "fair_reach", "missing fair search")
    if result["status"] == "verified-projected":
        require(first["status"] == "unverified" and first["reason"] not in ("", "-"), "missing refusal")
        if holds:
            raise ValueError(f"positive driver gap: {first['reason']}")
        exact(result["scope"], dict(omitted=SETTINGS, pending=[], constraints=[]), "wrong projection")
        require(result["engine"] in ("finite", "induction") and result["semantics"] == "v1.1",
                "wrong safety engine")
        require(not {"fair_reach", "failure", "states"} & result.keys() and "fair_reach" not in receipt
                and receipt["statement"] != "FairReachStatementV11.Claim", "claimed an omitted property")
        # The driver can try both finite and symbolic safety and return the earlier proof.
        for attempt in attempts[1:]:
            if attempt["status"] != "unverified":
                require(attempt["status"] == "verified-projected", "conflicting verdict")
                exact(attempt["omitted"], SETTINGS, "different omission")
        matching = [a for a in attempts if a["status"] == result["status"]
                    and a["statement"] == receipt["statement"]
                    and (a["route"] == "proposed") == (result["engine"] == "induction")]
        check_attempts(matching, MODEL, result)
        return f"omitted, no fair verdict ({first['reason']})"

    check_attempts(attempts, MODEL, result)
    require(len(attempts) == 1 and first["reason"] == "-", "missing fair audit")
    # This statement closes exactly the named occurrence. A full claim has no scope left.
    evidence = proof(holds)
    expected = dict(status="verified-full" if holds else "refuted", engine="induction", semantics="v1.1",
                    fair_reach=evidence, receipt=dict(request=request, statement="FairReachStatementV11.Claim",
                                                      fair_reach=evidence))
    if not holds:
        expected.update(states=1, failure=dict(propertyFalse=AT), scope=dict(omitted=[], pending=[], constraints=[]))
    exact(result, expected, "wrong fair claim")
    return "audited fair witnesses" if holds else "audited fair refutation"


def mutants(request: str, result: dict, attempts: list, other: str) -> None:
    for label, reason in [("swapped request", "wrong receipt request"), ("wrong horizon", "wrong fair claim"),
                          ("open target", "wrong fair claim"), ("missing audit", "invalid audit process count")]:
        changed, log = deepcopy(result), deepcopy(attempts)
        if label == "swapped request":
            changed["receipt"]["request"] = log[0]["request"] = other
        elif label == "missing audit":
            log[0]["audit"]["processes"] = 0
        else:
            for copy in (changed, changed["receipt"]):
                if label == "wrong horizon":
                    copy["fair_reach"]["bound"]["within"] = 0
                else:
                    copy["fair_reach"]["property"]["open"] = True
        try:
            verdict(request, changed, log, True)
        except ValueError as error:
            if str(error) != reason:
                raise
            print("rejected", label)
            continue
        raise ValueError(f"accepted {label}")


def main() -> None:
    for path in (ROOT / BIN, SOURCE):
        print(path.name, "sha256", sha256(path.read_bytes()).hexdigest())
    original = SOURCE.read_text()
    with TemporaryDirectory() as tmp:
        home = Path(tmp)
        # Save the exact input bytes, then exec the installed interpreter with the
        # original arguments and PATH. Leave stdout and the supervised process intact.
        capture = home / "python3"
        capture.write_text("""#!/bin/sh
set -eu
export PATH="$ORIGINAL_PATH"
cat > "$REQUEST_PATH"
exec "$ORIGINAL_PYTHON" "$@" < "$REQUEST_PATH"
""")
        capture.chmod(0o700)
        cases = {}
        errors = []
        for order in ORDERS:
            holds = 2 in order
            entry = home / f"starts-{order[0]}-{order[1]}.spock"
            source = fixture(original, order)
            entry.write_text(source)
            print(order, "sha256", sha256(source.encode()).hexdigest())
            try:
                case = collect(home, entry, holds)
                require(entry.read_text() == source, "scratch source changed")
                print(order, case[1]["engine"], verdict(*case, holds))
                cases[order] = case
            except (ValueError, KeyError) as error:
                errors.append(f"{order}: {error}")
        require(SOURCE.read_text() == original, "controls changed")
        require(len({case[0] for case in cases.values()}) == len(cases), "reused request")
        for order in ((0, 2), (2, 0)):
            if order in cases and order[::-1] in cases:
                print(order, "mutants")
                mutants(*cases[order], cases[order[::-1]][0])
        require(not errors, errors)


if __name__ == "__main__":
    main()
