"""Test inductive exclusion, including a two-step counterexample to a local shortcut."""
from pathlib import Path
import sys

from controls import engine
from exclusion import MODULES, prove
from run import HERE, ROOT, lane

LARGE = str((HERE / "exclusion.spock").relative_to(ROOT))
RECOVERY = "spock/specs/recovery_choices.spock"
MIXED = (RECOVERY, "no_rollback", (False, True))
CASES = (
    (RECOVERY, "recoverable", ()),
    (LARGE, "isolated", (False,)),
    (LARGE, "bounded", (False,)),
    (LARGE, "mixed", (False,)),
    (LARGE, "first_move", (False,)),
    (LARGE, "zero", (False,)),
    (LARGE, "two_moves", ()),
    (LARGE, "late", ()),
    (LARGE, "at_start", ()),
    (LARGE, "second_option", ()),
    (LARGE, "other_field", ()),
)


def proofs() -> None:
    runner = lane(MODULES)
    for entry, model, expected in (MIXED, *CASES):
        got = prove(runner, runner.out / model, entry, model)
        print(f"{model}: {got or 'open'}", flush=True)
        if got != expected:
            raise SystemExit(f"{model}: expected {expected}, got {got}")
    runner.compile(runner.out / "isolated", "Breaks", """import Result
open F0.V11 Exclusion
set_option Elab.async false
set_option maxRecDepth 65536
theorem two_steps : results graph "two_moves" = none := kernel_rfl%
theorem later_allowed : results graph "late" = none := kernel_rfl%
theorem already_there : results graph "at_start" = none := kernel_rfl%
theorem disjunction : results graph "second_option" = none := kernel_rfl%
theorem any_change : results graph "other_field" = none := kernel_rfl%
""")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        binary = Path(sys.argv[2]).resolve()
        engine(binary, ((RECOVERY, "no_rollback", "false", "property"),),
               failed="State::both_exits", unchecked=("State::can_settle_in_one",))
        engine(binary, tuple(
            (entry, name, "false" if answers else "open", "property" if answers else "ok")
            for entry, name, answers in CASES), LARGE)
    else:
        proofs()
