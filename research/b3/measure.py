"""Measure #585 with the pinned candidate's b3-perf process and report checks."""
from __future__ import annotations

import json
import math
from pathlib import Path
import runpy
from statistics import median
import sys

ROUNDS = 24
PAIRS = {"ordinary": ("base", "head"), "idle": ("head", "enabled"),
         "capture": ("plain", "active")}


def order(i: int) -> list[str]:
    # Cross pair position with within-pair order. A and A2 are fresh controls.
    test = ["control", "treatment"]
    noise = ["a", "a2"]
    if i % 2:
        test.reverse()
        noise.reverse()
    return test + noise if i % 4 < 2 else noise + test


def collect(root: Path, harness: Path) -> list[dict]:
    module = runpy.run_path(str(harness))
    measure = module["measure"]
    enabled = root / "capture/spock"
    binaries = dict(base=root / "base", head=root / "head", enabled=enabled,
                    plain=enabled, active=enabled)
    results = []
    for case in (*module["CASES"], ("tcommit.spock", "three_rms", 0)):
        spec, model, code = case
        reference = measure(binaries["base"], *case, False).report
        if spec == "tcommit.spock" and (reference["distinct"], reference["generated"],
                                        reference["depth"], reference["trace"]) != (34, 94, 7, []):
            raise ValueError("wrong tcommit closure")
        for contrast, (left, right) in PAIRS.items():
            if contrast == "capture" and spec == "kvstore.spock":
                continue
            expected = dict(reference, seen_set="plain") if contrast == "capture" else reference

            def run(arm: str) -> dict:
                sample = measure(binaries[arm], *case, arm == "active", plain=arm == "plain")
                if sample.report != expected:
                    raise ValueError(f"{model}/{arm}: {sample.report} differs from {expected}")
                return dict(wall_ms=sample.wall_ms, engine_ms=sample.engine_ms,
                            peak_bytes=sample.peak_bytes)

            run(left)
            run(right)
            samples = [{k: run(right if k == "treatment" else left) for k in order(i)}
                       for i in range(ROUNDS)]
            results.append(dict(report=expected, engine_exit=code, contrast=contrast,
                                left=left, right=right, samples=samples))
    return results


def stats(samples: list[dict], metric: str) -> dict:
    def values(key: str) -> list[float]:
        return [s[key][metric] for s in samples]

    if len(samples) != ROUNDS or any(list(s) != order(i) for i, s in enumerate(samples)):
        raise ValueError("incomplete or reordered experiment")
    if any(not math.isfinite(t) or t <= 0 for s in samples for t in (v[metric] for v in s.values())):
        raise ValueError("invalid timing")
    diffs = [r - l for l, r in zip(values("control"), values("treatment"), strict=True)]
    noise = sorted(abs(a - b) for a, b in zip(values("a"), values("a2"), strict=True))
    center = median(diffs)
    return dict(left=median(values("control")), right=median(values("treatment")),
                delta=center, mad=median(abs(t - center) for t in diffs),
                low=min(diffs), high=max(diffs), noise=noise[math.ceil(.9 * ROUNDS) - 1])


def render(data: list[dict]) -> str:
    lines = ["## Rust capture pairs", "",
             f"{ROUNDS} pairs each. Times in ms. Noise is p90 absolute A/A difference.",
             "RSS is the largest direct child peak in MiB per arm.", ""]
    for metric in ("wall_ms", "engine_ms"):
        lines += [f"### {metric}", "",
                  "| Model | Contrast | Control | Treatment | Paired Δ [min, max] | MAD | Noise | RSS |",
                  "|---|---|---:|---:|---:|---:|---:|---:|"]
        for row in data:
            samples = row["samples"]
            s = stats(samples, metric)
            rss = [max(sample[k]["peak_bytes"] for sample in samples) / 2**20
                   for k in ("control", "treatment")]
            lines.append(f'| {row["report"]["model"]} | {row["contrast"]} | {s["left"]:.5f} '
                         f'| {s["right"]:.5f} | {s["delta"]:+.5f} [{s["low"]:+.5f}, {s["high"]:+.5f}] '
                         f'| {s["mad"]:.5f} | {s["noise"]:.5f} | {rss[0]:.1f}/{rss[1]:.1f} |')
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    output = Path(sys.argv[1])
    raw = output / "samples.json"
    if len(sys.argv) == 4:
        with raw.open("x") as f:
            json.dump(collect(Path(sys.argv[2]), Path(sys.argv[3])), f, indent=2, allow_nan=False)
    (output / "report.md").write_text(render(json.loads(raw.read_text())))
