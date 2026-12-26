"""Compare progress proofs with Spock, including models where stuttering would give a wrong answer."""
import sys
from pathlib import Path

from controls import engine
from progress import MODULES, prove
from run import HERE, ROOT, lane

ROUTES = "spock/examples/recovery_routes.spock"
CHOICES = "spock/specs/recovery_choices.spock"
LARGE = str((HERE / "progress.spock").relative_to(ROOT))
CASES = (
    (ROUTES, "can_wait_forever", "true", "ok"),
    (ROUTES, "recovery_not_inevitable", "false", "property"),
    (CHOICES, "may_retry_forever", "false", "property"),
    (LARGE, "optional", "true", "ok"),
    (LARGE, "avoid", "false", "property"),
    (LARGE, "bounded", "false", "property"),
    (LARGE, "mixed", "open", "property"),
    (LARGE, "mixed_avoid", "false", "property"),
)
SMALL = (
    (LARGE, "wait_only", "open", "property"),
    (LARGE, "forced", "open", "ok"),
    (LARGE, "ended", "true", "ok"),
)


def proofs() -> None:
    runner = lane(MODULES)
    for entry, model, expected, _ in CASES + SMALL:
        got = prove(runner, runner.out / model, entry, model)
        print(f"{model}: proof {got}", flush=True)
        if got != expected:
            raise SystemExit(f"{model}: expected {expected}, got {got}")

    # The engine's progressing paths forbid stuttering where a change is available.
    runner.compile(runner.out / "optional", "Breaks", """import Result
open F0.V11 BranchRegion
set_option Elab.async false
set_option maxRecDepth 65536
theorem stutter_cannot_witness : decideSource graph "wait_only" = none := kernel_rfl%
theorem stutter_cannot_refute : decideSource graph "forced" = none := kernel_rfl%
theorem one_start_is_short : decideSource graph "mixed" = none := kernel_rfl%
""")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        binary = Path(sys.argv[2]).resolve()
        engine(binary, CASES, LARGE)
        engine(binary, SMALL)
    else:
        proofs()
