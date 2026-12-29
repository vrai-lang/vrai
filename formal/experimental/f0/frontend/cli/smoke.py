"""From the binary to the Lean audit on four claims. exercise.py is the whole attack.

    python3 -B smoke.py BINARY

A fair refinement is proved, a wrong map is refuted, and one symbolic proof covers step properties and
`refines` together. The last one is bakery::two_procs, with 655,200 states. The CLI reads nothing but the
source, and the proposer finds what carries an induction when the source does not state it, so a copy of either
source that lost an invariant is proved as well.
"""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
FAIRLY = "formal/experimental/f0/frontend/v11/controls/fair_refine/cases.spock"
CONTROLS = HERE.parent / "v11_sym/controls"
BAKERY = "spock/specs/bakery.spock"
CONSENT = "--experimental-allow-projection"
# The language features that the binary of `just build` reads beyond the default ones. Every record names them.
PROFILE = ["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"]


def need(ok: bool, seen: object) -> None:
    """A check that PYTHONOPTIMIZE cannot strip, as it strips an assert."""
    if not ok:
        raise SystemExit(f"smoke failed: {seen}")


def check(binary: str, source: str, model: str, *flags: str) -> dict:
    """What the binary claims, with an exit code that fits the status."""
    command = [binary, "check", source, "--model", model, "--experimental-source-certificate", *flags]
    start = perf_counter()
    done = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, timeout=1800)
    record = json.loads(done.stdout)
    result = record.pop("result")
    print(f"{source} {model} {' '.join(flags)} {perf_counter() - start:.1f}s exit {done.returncode}: "
          f"{json.dumps(result)}", flush=True)
    need(record.keys() == {"model", "experimental", "unsigned", "profile"}, record)
    need(record["model"] == model and record["profile"] == PROFILE, record)
    need(record["experimental"] is True and record["unsigned"] is True, record)
    need(done.returncode == {"refuted": 1, "unverified": 15}.get(result["status"], 0),
         f"exit {done.returncode} with {result}")
    return result


def need_json(actual: object, expected: object) -> None:
    """Keep JSON false, 0 and 0.0 distinct even inside a list of requests or clauses."""
    need(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
         dict(expected=expected, actual=actual))


def fair_target(found: dict, mapping: str) -> None:
    """Both models ask about target::rises, whose only clause is weak fairness of up."""
    need(found.get("engine") == "finite" and found.get("semantics") == "v1.1", found)
    receipt = found.get("receipt")
    need(isinstance(receipt, dict) and receipt.keys() == {"statement", "request"}, found)
    need(receipt["statement"] == "FairRefineStatementV11.Claim", found)
    request = receipt.get("request")
    need(isinstance(request, str) and re.fullmatch(r"[0-9a-f]{64}", request) is not None, found)

    closed = dict(position=3, index=0, open=False)
    spec = str(Path(FAIRLY).with_name("target.spock")) + "#rises"
    need_json(found.get("refinements"), [dict(closed, spec=[spec], map=["State", mapping], standing="fair")])
    weak = dict(position=2, index=0, strong=False, names=[], values=[])
    strong = dict(weak, index=1, strong=True)
    need_json(found.get("fair"), dict(request=request, fairness=[weak, strong], vacant=[],
                                      requests=[dict(closed, standing=dict(selected=[weak]))]))


def fair_refinement(binary: str) -> None:
    found = check(binary, FAIRLY, "arrives")
    need(found["status"] == "verified-full" and "failure" not in found and "scope" not in found, found)
    fair_target(found, "low")


def wrong_map(binary: str) -> None:
    """With consent, so that the refusal is the step and not a missing permission."""
    found = check(binary, FAIRLY, "wrong_step", CONSENT)
    need(found["status"] == "refuted", found)
    fair_target(found, "same")
    need_json(found.get("failure"), dict(refinementStep=dict(position=3, index=0)))
    need_json(found.get("scope"), dict(omitted=[["fairness", 2]], constraints=[], pending=[]))


def edited(path: Path, old: str, new: str) -> str:
    text = path.read_text()
    need(text.count(old) == 1, (path, old))
    return text.replace(old, new)


def steps_and_maps(binary: str) -> None:
    """The ring has fewer states than a replay may hold, and under this limit only a proof by induction can settle it.
    Its author states an invariant that is inductive in a file of its own, and here it is listed. The proposer finds
    what carries the induction without that."""
    passed = (CONTROLS / "ring_hint.spock").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        ring = Path(tmp).resolve() / "ring.spock"
        spec = ring.with_name("ring_spec.spock")
        shutil.copyfile(CONTROLS / "ring_spec.spock", spec)

        def induction(source: str) -> str:
            ring.write_text(source + passed)
            found = check(binary, str(ring), "three_steps", "--experimental-source-limit", "1")
            receipt = found.get("receipt")
            need(isinstance(receipt, dict), found)
            request = receipt.get("request")
            need(isinstance(request, str) and re.fullmatch(r"[0-9a-f]{64}", request) is not None, found)
            # The proposer runs first even when the source lists State::passed.
            need_json(found, dict(
                status="verified-full", engine="induction", semantics="v1.1",
                receipt=dict(statement="RefineStatementV11.Claim", invariants="proposed", request=request),
                refinements=[dict(position=5, index=0, spec=[f"{spec}#main"], map=["State", "as_spec"],
                                  standing="selected", open=False)],
                step_properties=dict(position=7, names=["at_rest"])))
            return request

        source = CONTROLS / "ring.spock"
        listed = induction(edited(source, "[State::sound]", "[State::sound, State::passed]"))
        unlisted = induction(source.read_text())
        need(listed != unlisted, f"both ring sources returned request {listed}")


def compiled_writer(binary: str) -> None:
    """The proposer finds what carries the induction when the source does not state it."""
    found = check(binary, BAKERY, "two_procs")
    need(found["status"] == "verified-full" and found["engine"] == "induction", found)
    # The proof succeeds beyond the engine's search budget.
    need(found.get("engine_comparison") == "not-compared", found)
    with tempfile.TemporaryDirectory() as tmp:
        weak = Path(tmp) / "bakery.spock"
        weak.write_text(edited(ROOT / BAKERY, "[State::mutual_exclusion, State::iinv]", "[State::mutual_exclusion]"))
        found = check(binary, str(weak), "two_procs")
        need(found["status"] == "verified-full" and found["engine"] == "induction", found)


def main() -> None:
    binary = str(Path(sys.argv[1]).resolve(strict=True))
    for case in (fair_refinement, wrong_map, steps_and_maps, compiled_writer):
        case(binary)
        print("passed:", case.__name__, flush=True)


if __name__ == "__main__":
    main()
