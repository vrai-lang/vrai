"""Hosted OPS-101 replay and paired timings, using the original probe and comparator."""
from pathlib import Path
from statistics import median
import subprocess
import sys

# Red baseline, keyed by fixture and the comparator's differing dimensions.
BASE = {
    "caller_fault_first": ("DIAGNOSTIC", "identity"),
    "enabled_guard_then_bind": ("DIAGNOSTIC", "identity"),
    "no_caller_fault": ("DIAGNOSTIC", "emitted"),
    "constraint_excluded": ("DIAGNOSTIC", "emitted"),
    "invariant_vs_callee_fault": ("OUTCOME", "category,identity,trace,emitted"),
    "constraint_excluded_invariant": ("OUTCOME", "category,identity,trace,emitted"),
}
COPIES = 64
ARMS = ("base", "head")


def replay(work: Path, arm: str, batch: Path) -> tuple[bytes, float, int]:
    stats = work / "timing"
    output = subprocess.check_output([
        "/usr/bin/time", "-f", "%e %M", "-o", stats,
        "lake", "env", "lean", "-j1", "--run", "NestedEvents.lean", str(batch),
    ], cwd=work / arm / "formal/SpockIR")
    wall, rss = stats.read_text().split()
    return output, float(wall), int(rss)


def check(work: Path, arm: str) -> bytes:
    data, _, _ = replay(work, arm, work / "inputs.jsonl")
    (work / "lean.jsonl").write_bytes(data)
    reader = work / arm / "docs/research/nested-call-ordering/lean_compare.py"
    result = subprocess.run([sys.executable, "-B", reader, "check", work],
                            stdout=subprocess.PIPE, text=True)
    print(arm, result.stdout, sep="\n", flush=True)
    rows = [s.split("\t") for s in result.stdout.splitlines()[1:] if "\t" in s]
    differences = {r[0]: (r[3], r[4]) for r in rows if r[3] != "agree"}
    expected = BASE if arm == "base" else {}
    if len(rows) != 16 or differences != expected or result.returncode != int(bool(expected)):
        raise ValueError(f"{arm}: unexpected OPS-101 result {differences}")
    return data


def stress(work: Path, case: str) -> None:
    """Time identical guarded leaves. Each checks 8192 branching calls."""
    stats = work / "timing"
    times: dict[str, list[float]] = {k: [] for k in ARMS}
    peaks: dict[str, list[int]] = {k: [] for k in ARMS}
    for pair in range(7):  # one warmup and six balanced pairs
        for arm in ARMS if pair % 2 == 0 else reversed(ARMS):
            subprocess.run([
                "/usr/bin/time", "-f", "%e %M", "-o", stats,
                "lake", "env", "lean", "-j1", work / "stress" / f"{case}.lean",
            ], cwd=work / arm / "formal/SpockIR", check=True)
            wall, rss = stats.read_text().split()
            print(f"{case} pair={pair} arm={arm} wall_s={wall} peak_KiB={rss}", flush=True)
            if pair:
                times[arm].append(float(wall))
                peaks[arm].append(int(rss))
    summarize(case, times, peaks)


def main(work: Path) -> None:
    expected = {arm: check(work, arm) * COPIES for arm in ARMS}
    batch = work / "batch.jsonl"
    batch.write_bytes((work / "inputs.jsonl").read_bytes() * COPIES)
    times: dict[str, list[float]] = {k: [] for k in ARMS}
    peaks: dict[str, list[int]] = {k: [] for k in ARMS}
    for pair in range(9):  # one warmup and eight balanced pairs
        for arm in ARMS if pair % 2 == 0 else reversed(ARMS):
            data, wall, rss = replay(work, arm, batch)
            if data != expected[arm]:
                raise ValueError(f"{arm} output changed in pair {pair}")
            print(f"pair={pair} arm={arm} wall_s={wall} peak_KiB={rss}", flush=True)
            if pair:
                times[arm].append(wall)
                peaks[arm].append(rss)
    summarize(f"{COPIES * 16} inputs", times, peaks)
    for case in ("Clean", "Early"):
        stress(work, case)


def summarize(case: str, times: dict[str, list[float]], peaks: dict[str, list[int]]) -> None:
    for arm in ARMS:
        print(f"{case} {arm} median_s={median(times[arm])} max_KiB={max(peaks[arm])}")
    ratios = [(b / a - 1) * 100 for a, b in zip(times["base"], times["head"], strict=True)]
    change = median(ratios)
    mad = median(abs(x - change) for x in ratios)
    print(f"{case}, paired median delta={change:+.2f}% MAD={mad:.2f} pp")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
