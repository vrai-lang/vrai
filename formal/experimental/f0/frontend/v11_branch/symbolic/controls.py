"""Cross-check the kernel results against the ordinary engine. No verdict is an input to search."""
from pathlib import Path
import json
import subprocess
import sys

from run import HERE, ROOT, lane

CORPUS = "spock/specs/fair_recovery.spock"
LARGE = str((HERE / "controls.spock").relative_to(ROOT))
PAIR = "ci/language_pairs/last/continuation.spock"
JUNCTION = str((HERE / "junction.spock").relative_to(ROOT))
CASES = (
    (PAIR, "extendible_ok", "true", "ok"),
    (PAIR, "extendible_bad", "false", "property"),
    (PAIR, "prompt_ok", "true", "ok"),
    (PAIR, "prompt_bad", "false", "property"),
    (JUNCTION, "fork", "true", "ok"),
    (JUNCTION, "parked", "false", "property"),
    (JUNCTION, "one_change", "true", "ok"),
    (JUNCTION, "parked_one_change", "false", "property"),
    (JUNCTION, "one_exit", "open", "property"),
    (CORPUS, "fair", "true", "ok"),
    (CORPUS, "unfair_parking", "false", "property"),
    (CORPUS, "ordinary", "unsupported", "ok"),
    (LARGE, "timely", "true", "ok"),
    (LARGE, "unfair", "false", "property"),
    (LARGE, "released", "true", "ok"),
    (LARGE, "detour", "open", "property"),
    (LARGE, "zero", "open", "property"),
    (LARGE, "start_goal", "true", "ok"),
    (LARGE, "partial", "open", "property"),
    (LARGE, "broken", "open", "error"),
)


def engine(spock: Path, cases: tuple[tuple[str, str, str, str], ...] = CASES,
           large: str = LARGE, *, failed: str | None = None,
           unchecked: tuple[str, ...] = ()) -> None:
    for entry, model, expected, stock in cases:
        result = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                                cwd=ROOT, capture_output=True, timeout=60)
        if not result.stdout:
            raise SystemExit(f"{model}: engine gave no report. {result.stderr.decode()}")
        report = json.loads(result.stdout)
        kind = report["outcome"]["kind"]
        count = report["distinct"]
        print(f"{model}: Spock {kind}, {count} distinct", flush=True)
        if kind != stock:
            raise SystemExit(f"{model}: expected {stock}, saw {report}")
        if failed and report["outcome"].get("name") != failed:
            raise SystemExit(f"{model}: expected failure of {failed}, saw {report['outcome']}")
        if stock != "error" and tuple(report.get("unchecked", [])) != unchecked:
            raise SystemExit(f"{model}: expected unchecked {unchecked}, saw {report.get('unchecked')}")
        if unchecked:
            print(f"{model}: unchecked {unchecked}", flush=True)
        if expected in {"true", "false"} and kind != ("ok" if expected == "true" else "property"):
            raise SystemExit(f"{model}: engine disagrees with proof {expected}")
        if entry == large and stock != "error" and count <= 10_000:
            raise SystemExit(f"{model}: no longer exercises a model beyond the default closure cap")


def proofs() -> None:
    runner = lane()
    for entry, model, expected, _ in CASES:
        got = runner.prove(runner.out / model, entry, model)
        print(f"{model}: proof {got}", flush=True)
        if got != expected:
            raise SystemExit(f"{model}: expected {expected}, got {got}")

    # Transfer one real positive certificate to other questions in the same graph.
    # Change the bound, goal, transition, available starts and fairness separately.
    runner.compile(runner.out / "timely", "Breaks", """import Result
open F0.V11 FairReach
set_option Elab.async false
set_option maxRecDepth 65536
def short : Question := question% "source.json" "zero"
def detour : Question := question% "source.json" "detour"
def more : Question := question% "source.json" "partial"
def bad : Question := question% "source.json" "broken"
def owed : Question := question% "source.json" "unfair"
def free : Question := question% "source.json" "released"
def released : Evidence := proposal% "source.json" "released"
theorem late : accepts short evidence = false := kernel_rfl%
theorem illegal_step : accepts detour evidence = false := kernel_rfl%
theorem missing_start : accepts more evidence = false := kernel_rfl%
theorem fault_off_path : accepts bad evidence = false := kernel_rfl%
theorem other_goal : accepts owed evidence = false := kernel_rfl%
theorem wrong_fairness : accepts owed released = false := kernel_rfl%
theorem not_a_trap : accepts free .traps = false := kernel_rfl%
theorem empty_paths : accepts question (.paths []) = false := kernel_rfl%
""")
    print("8 invalid certificates rejected")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        engine(Path(sys.argv[2]).resolve())
    else:
        proofs()
