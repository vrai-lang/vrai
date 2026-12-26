"""Reject shortened deadlines, invalid fields and step failures away from the witness."""
import sys
from pathlib import Path

from controls import engine
from orders import MODULES, prove
from run import HERE, ROOT, lane

LARGE = str((HERE / "orders.spock").relative_to(ROOT))
CASES = (
    ("spock/examples/snapshot_order.spock", "both_orders_reachable", "true", "ok"),
    (LARGE, "both", "true", "ok"),
    (LARGE, "short", "open", "property"),
)
EARLY = (
    (LARGE, "sideways", "open", "step_property"),
    (LARGE, "outside", "open", "invariant"),
)


def proofs() -> None:
    runner = lane(MODULES)
    for entry, model, answer, _ in CASES + EARLY:
        got = prove(runner, runner.out / model, entry, model)
        print(f"{model}: {got or 'open'}", flush=True)
        if got != int(answer == "true"):
            raise SystemExit(f"{model}: expected {answer}, got {got} proofs")
    runner.compile(runner.out / "both", "Breaks", """import Result
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
theorem misses_deadline : Orders.checkSource graph "short" = none := kernel_rfl%
theorem second_step_property : Orders.checkSource graph "sideways" = none := kernel_rfl%
theorem outside_range : Orders.checkSource graph "outside" = none := kernel_rfl%
""")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        binary = Path(sys.argv[2]).resolve()
        engine(binary, CASES, LARGE)
        # A step or type failure stops the engine before the graph checks.
        engine(binary, EARLY, unchecked=("State::after_two",))
    else:
        proofs()
