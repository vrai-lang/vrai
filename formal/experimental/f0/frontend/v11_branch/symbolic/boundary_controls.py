"""Check the boundary even on states outside the witness."""
import sys
from pathlib import Path

from controls import engine
from boundary import MODULES, prove
from run import HERE, ROOT, lane

LARGE = str((HERE / "boundary.spock").relative_to(ROOT))
CASES = (
    ("spock/examples/reset_cause.spock", "same_open_reader", "true", "ok"),
    (LARGE, "saved", "true", "ok"),
    (LARGE, "one_bit", "open", "property"),
    (LARGE, "moves_again", "open", "ok"),
    (LARGE, "parked", "true", "ok"),
    (LARGE, "invalid", "open", "error"),
)


def proofs() -> None:
    runner = lane(MODULES)
    for entry, model, answer, _ in CASES:
        got = prove(runner, runner.out / model, entry, model)
        print(f"{model}: {got or 'open'}", flush=True)
        if got != int(answer == "true"):
            raise SystemExit(f"{model}: expected {answer}, got {got} proofs")
    runner.compile(runner.out / "saved", "Breaks", """import Result
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
theorem missing : Boundary.checkSource graph "one_bit" = none := kernel_rfl%
theorem raw_move : Boundary.checkSource graph "moves_again" = none := kernel_rfl%
theorem hidden_fault : Boundary.checkSource graph "invalid" = none := kernel_rfl%
""")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        engine(Path(sys.argv[2]).resolve(), CASES, LARGE)
    else:
        proofs()
