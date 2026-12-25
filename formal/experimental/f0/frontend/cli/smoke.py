"""From the binary to the Lean audit on four claims. exercise.py is the whole attack.

    python3 -B smoke.py BINARY

A fair refinement is proved, a wrong map is refuted, and one symbolic proof covers step properties and
`refines` together. No row of symbolic.tsv asks for both, so the third claim adds one for a control of
v11_sym and takes it away again. The same row with either setting missing must not report Full. The last one
is barriers::six, whose certificate only the compiled writer finds in time. With a hint that lost a conjunct
it must conclude nothing.
"""
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
REGISTRY = HERE / "symbolic.tsv"
FAIRLY = "formal/experimental/f0/frontend/v11/controls/fair_refine/cases.spock"
RING = "formal/experimental/f0/frontend/v11_sym/controls/ring.spock"
BARRIERS = "spock/specs/barriers.spock"
HINTS = HERE.parent / "v11_sym/hints"
CONSENT = "--experimental-allow-projection"
# The places of `refines` and of `step_properties` in `three_steps`, as v11_sym/refines.py passes them.
MAPS, EDGES = "maps=5", "edges=7"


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
    need(record == dict(model=model, experimental=True, unsigned=True), record)
    need(done.returncode == {"refuted": 1, "unverified": 15}.get(result["status"], 0),
         f"exit {done.returncode} with {result}")
    return result


def fair_refinement(binary: str) -> None:
    found = check(binary, FAIRLY, "arrives")
    need(found["status"] == "verified-full" and found["engine"] == "finite", found)
    need([(e["standing"], e["open"]) for e in found["refinements"]] == [("fair", False)], found)


def wrong_map(binary: str) -> None:
    """With consent, so that the refusal is the step and not a missing permission."""
    found = check(binary, FAIRLY, "wrong_step", CONSENT)
    need(found["status"] == "refuted", found)
    need(found["failure"] == dict(refinementStep=dict(position=3, index=0)), found)


def steps_and_maps(binary: str) -> None:
    kept = REGISTRY.read_bytes()
    digest = sha256((ROOT / RING).read_bytes()).hexdigest()

    def asked(options: str, *flags: str) -> dict:
        row = [digest, RING, "-", "three_steps", "controls/ring_hint.spock::template", options, "8"]
        REGISTRY.write_bytes(kept + ("\t".join(row) + "\n").encode())
        return check(binary, RING, "three_steps", *flags)

    try:
        full = asked(f"{MAPS} {EDGES}")
        need(full["status"] == "verified-full" and full["engine"] == "induction", full)
        need(full["step_properties"]["names"] == ["at_rest"], full)
        need([e["open"] for e in full["refinements"]] == [False], full)
        for alone, lost in ((MAPS, "step_properties"), (EDGES, "refines")):
            found = asked(alone, CONSENT)
            # Projected and not merely "not Full", so that a proof that broke for another reason cannot pass.
            need(found["status"] == "verified-projected", (alone, found))
            need(lost in [kind for kind, _ in found["scope"]["omitted"]], (alone, found))
    finally:
        REGISTRY.write_bytes(kept)


def compiled_writer(binary: str) -> None:
    """The row of symbolic.tsv is the real one. Then the same row names a copy of its hint without the invariant
    that counts the processes in, so that what is left is not inductive."""
    found = check(binary, BARRIERS, "six")
    need(found["status"] == "verified-full" and found["engine"] == "induction", found)
    need([e["open"] for e in found["refinements"]] == [False], found)

    kept = REGISTRY.read_bytes()
    real, weak = HINTS / "barriers.spock", HINTS / "smoke_barriers.spock"
    hint, conjunct = real.read_text(), "State::counted, "
    row = f"hints/{real.name}::".encode()
    need(hint.count(conjunct) == 1 and kept.count(row) == 1, (conjunct, row))
    try:
        weak.write_text(hint.replace(conjunct, ""))
        REGISTRY.write_bytes(kept.replace(row, f"hints/{weak.name}::".encode()))
        found = check(binary, BARRIERS, "six")
        need(found["status"] == "unverified" and found["reason"].startswith("no symbolic certificate: "), found)
    finally:
        REGISTRY.write_bytes(kept)
        weak.unlink(missing_ok=True)


def main() -> None:
    binary = str(Path(sys.argv[1]).resolve(strict=True))
    for case in (fair_refinement, wrong_map, steps_and_maps, compiled_writer):
        case(binary)
        print("passed:", case.__name__, flush=True)


if __name__ == "__main__":
    main()
