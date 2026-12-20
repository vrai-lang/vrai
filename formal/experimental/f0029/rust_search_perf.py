"""Paired, local #585 smoke measurement. No Lean or hosted performance claim."""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
import json
import os
from pathlib import Path
import runpy
from statistics import median
import subprocess
import sys
from tempfile import TemporaryFile
from time import monotonic_ns

SPECS = Path(__file__).resolve().parents[3] / "spock/specs"
PLAIN = runpy.run_path(str(SPECS.parent / "crates/spock/src/certified_run.py"))["ENV"]
CASES = (("lost_update.spock", "one_proc", 0), ("lost_update.spock", "two_procs", 12),
         ("kvstore.spock", "three_keys", 0))


@dataclass
class Sample:
    report: dict
    wall_ms: float
    engine_ms: float
    peak_bytes: int


def measure(binary: Path, spec: str, model: str, expected: int, capture: bool,
            *, plain: bool = False) -> Sample:
    args = [binary, "check", spec, "--root", ".", "--model", model]
    if capture:
        args.extend(["--experimental-certified-run", "--experimental-require-certification"])
    else:
        args.extend(["--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                     "--ignore-expect", "--json"])
    # Read one child's resource record. RUSAGE_CHILDREN would include previous binaries.
    with TemporaryFile() as out, TemporaryFile() as err:
        start = monotonic_ns()
        with subprocess.Popen(args, cwd=SPECS, env=PLAIN if plain else {},
                              stdout=out, stderr=err) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        wall = (monotonic_ns() - start) / 1e6
        out.seek(0)
        err.seek(0)
        raw, log = out.read(), err.read()
    if child.returncode != (15 if capture else expected) or log:
        raise ValueError(f"{binary} {model}: exit {child.returncode}, {log[:500]!r}, {raw[:500]!r}")
    result = json.loads(raw)
    if capture:
        if (result["exit"] != 15 or result["verdict"] != "incomplete"
                or result["evidence"] is not None or "claim" in result
                or result["engine"]["exit"] != expected):
            raise ValueError(f"{model}: capture-only contract changed")
        result = result["engine"]["report"]
    if (result["model"] != model or result["spec"] != spec or result.get("cached")
            or result["unchecked"] or result["warnings"] or result["passed"] != (expected == 0)
            or result["outcome"]["kind"] != ("ok" if expected == 0 else "invariant")):
        raise ValueError(f"{binary} {model}: unexpected report {result}")
    if spec == "lost_update.spock":
        if expected == 0 and (result["distinct"] != 3 or result["trace"]):
            raise ValueError("wrong closure")
        if expected == 12 and (result["outcome"]["name"] != "State::no_lost_update"
                               or len(result["trace"]) != 5):
            raise ValueError("wrong failure")
    engine = result.pop("seconds") * 1000
    return Sample(result, wall, engine, usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))


def summary(samples: list[Sample]) -> dict:
    elapsed = [s.wall_ms for s in samples]
    center = median(elapsed)
    return dict(n=len(samples), median_wall_ms=round(center, 3),
                wall_mad_ms=round(median(abs(t - center) for t in elapsed), 3),
                median_engine_ms=round(median(s.engine_ms for s in samples), 3),
                peak_bytes=max(s.peak_bytes for s in samples))


def compare(root: Path) -> None:
    binaries = {"baseline": root / "base", "ordinary": root / "head",
                "idle": root / "capture/spock"}
    if len({p.stat().st_ino for p in binaries.values()}) != 3:
        raise ValueError("need three independent builds")
    for case in CASES:
        spec, model, code = case
        reference = measure(binaries["baseline"], *case, False).report

        def checked(key: str, expected: dict, *, capture: bool = False, plain: bool = False) -> Sample:
            sample = measure(binaries[key], *case, capture, plain=plain)
            if sample.report != expected:
                diff = [k for k in expected.keys() | sample.report.keys()
                        if k not in expected or k not in sample.report or sample.report[k] != expected[k]]
                raise ValueError(f"{key} {model}: changed report fields {diff}")
            return sample

        for key in binaries:
            checked(key, reference)
        results: dict[str, list[Sample]] = {k: [] for k in binaries}
        for order in list(permutations(binaries)) * 3:
            for key in order:
                results[key].append(checked(key, reference))
        if spec == "lost_update.spock":
            # #273 forces the plain VM. Compare to that same execution profile,
            # including the exact seen_set, without weakening the ordinary checks.
            plain_report = dict(reference, seen_set="plain")
            checked("baseline", plain_report, plain=True)
            checked("ordinary", plain_report, plain=True)
            results.update(plain=[], capture=[])
            for i in range(7):
                for active in (bool(i % 2), not bool(i % 2)):
                    sample = checked("idle", plain_report, capture=active, plain=not active)
                    if i:
                        results["capture" if active else "plain"].append(sample)
        print(json.dumps(dict(model=model, exit=code, distinct=reference["distinct"],
                              generated=reference["generated"], depth=reference["depth"],
                              seen_set=reference["seen_set"],
                              samples={k: summary(v) for k, v in results.items()})), flush=True)


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
