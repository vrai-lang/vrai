"""Compare independent symbolic choices and strict next steps with Spock."""
import sys
from pathlib import Path

from choices import LIBRARY, prove
from controls import engine
from run import HERE, ROOT, lane

LARGE = str((HERE / "choices.spock").relative_to(ROOT))
RECOVERY = "spock/specs/recovery_choices.spock"
CASES = (
    ("spock/examples/recovery_routes.spock", "every_site_recoverable", 1, "ok"),
    ("spock/specs/fair_recovery.spock", "ordinary", 1, "ok"),
    (RECOVERY, "recoverable", 2, "ok"),
    (LARGE, "exits", 5, "ok"),
    (LARGE, "short", 0, "property"),
    (LARGE, "too_wide", 0, "property"),
    (LARGE, "stutter", 0, "property"),
)

# Spock stops after the first failing property. Check the exact unjudged suffix.
ROLLBACK = (RECOVERY, "no_rollback", 0, "property")
MISSING = (LARGE, "missing", 0, "property")


def proofs() -> None:
    runner = lane(LIBRARY)
    for entry, model, expected, _ in (*CASES, ROLLBACK, MISSING):
        got = prove(runner, runner.out / model, entry, model)
        print(f"{model}: {got} proved" if got else f"{model}: open", flush=True)
        if got != expected:
            raise SystemExit(f"{model}: expected {expected} proofs, got {got}")

    runner.compile(runner.out / "exits", "Breaks", """import Result
open F0.V11 LocalChoices
set_option Elab.async false
set_option maxRecDepth 65536
theorem lost_option : checkSource graph "missing" = none := kernel_rfl%
theorem over_bound : checkSource graph "short" = none := kernel_rfl%
theorem misses_later_state : checkSource graph "too_wide" = none := kernel_rfl%
theorem same_is_not_next : checkSource graph "stutter" = none := kernel_rfl%
theorem incomplete : checkSource graph "exits" ≠ some (places.drop 1) := by
  rw [accepted]
  decide
""")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        binary = Path(sys.argv[2]).resolve()
        engine(binary, tuple((entry, name, "true" if count else "open", kind)
                             for entry, name, count, kind in CASES), LARGE)
        engine(binary, ((RECOVERY, "no_rollback", "open", "property"),),
               failed="State::both_exits", unchecked=("State::can_settle_in_one",))
        engine(binary, ((LARGE, "missing", "open", "property"),), LARGE,
               failed="State::choices",
               unchecked=("State::immediate", "State::nested", "State::within_one", "State::here"))
    else:
        proofs()
