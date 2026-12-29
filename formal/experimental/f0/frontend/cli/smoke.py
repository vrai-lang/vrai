"""From the binary to the Lean audit on four claims. exercise.py is the whole attack.

    python3 -B smoke.py BINARY

A fair refinement is proved, a wrong map is refuted, and one symbolic proof covers step properties and
`refines` together. The last one is bakery::two_procs, with 655,200 states. The CLI reads nothing but the
source, and the proposer finds what carries an induction when the source does not state it, so a copy of either
source that lost an invariant is proved as well.
"""
import json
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


def fair_refinement(binary: str) -> None:
    found = check(binary, FAIRLY, "arrives")
    need(found["status"] == "verified-full" and found["engine"] == "finite", found)
    refinements = found["refinements"]
    need(len(refinements) == 1 and refinements[0]["standing"] == "fair" and refinements[0]["open"] is False, found)


def wrong_map(binary: str) -> None:
    """With consent, so that the refusal is the step and not a missing permission."""
    found = check(binary, FAIRLY, "wrong_step", CONSENT)
    need(found["status"] == "refuted", found)
    need(found["failure"] == dict(refinementStep=dict(position=3, index=0)), found)
    step = found["failure"]["refinementStep"]
    need(type(step["position"]) is int and type(step["index"]) is int, found)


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
        shutil.copyfile(CONTROLS / "ring_spec.spock", Path(tmp) / "ring_spec.spock")
        ring = Path(tmp) / "ring.spock"
        asked = lambda: check(binary, str(ring), "three_steps", "--experimental-source-limit", "1")  # noqa: E731
        ring.write_text(edited(CONTROLS / "ring.spock", "[State::sound]", "[State::sound, State::passed]") + passed)
        full = asked()
        need(full["status"] == "verified-full" and full["engine"] == "induction", full)
        # Too large for replay, but the engine finished its search.
        need("engine_comparison" not in full, full)
        need(full["step_properties"]["names"] == ["at_rest"], full)
        refinements = full["refinements"]
        need(len(refinements) == 1 and refinements[0]["open"] is False, full)
        ring.write_text((CONTROLS / "ring.spock").read_text() + passed)
        found = asked()
        need(found["status"] == "verified-full" and found["engine"] == "induction", found)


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
