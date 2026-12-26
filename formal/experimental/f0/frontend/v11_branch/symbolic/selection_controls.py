"""Run the same selector on the branching cohort and independent controls."""
from pathlib import Path
import sys

from automatic import MODULES, decide
from controls import engine
from run import HERE, ROOT, lane

FAIR = "spock/specs/fair_recovery.spock"
ROUTES = "spock/examples/recovery_routes.spock"
CHOICES = "spock/specs/recovery_choices.spock"
COHORT = (
    (FAIR, "ordinary", "true"),
    (FAIR, "fair", "true"),
    (FAIR, "unfair_parking", "false"),
    (ROUTES, "every_site_recoverable", "true"),
    (ROUTES, "can_wait_forever", "true"),
    (ROUTES, "recovery_not_inevitable", "false"),
    (CHOICES, "recoverable", "true true"),
    (CHOICES, "no_rollback", "false true"),
    (CHOICES, "may_retry_forever", "false"),
    ("spock/examples/reset_cause.spock", "same_open_reader", "true"),
    ("spock/examples/snapshot_order.spock", "both_orders_reachable", "true"),
)
IMPORTS = (
    ("selection_import", "imported", "false", "property"),
    ("selection_import", "already_done", "true", "ok"),
    ("selection_import", "no_rollback", "true", "ok"),
    ("selection_import", "no_wait", "false", "property"),
    ("selection_import", "fair", "true", "ok"),
    ("selection_import", "ordered", "true", "ok"),
    ("selection_import", "late", "false", "property"),
    ("selection_import", "in_time", "true", "ok"),
    ("selection_write", "saved", "true", "ok"),
    ("selection_import", "mixed", "unsupported", "ok"),
)
CONTROL = (
    ("selection", "no_rollback", "true"),
    ("selection", "mixed", "unsupported"),
    ("controls", "timely", "true"),
    ("progress", "optional", "true"),
    ("choices", "exits", "true true true true true"),
    ("exclusion", "isolated", "false"),
    ("boundary", "saved", "true"),
    ("orders", "both", "true"),
    ("controls", "broken", "open"),
    ("choices", "stutter", "open"),
    ("boundary", "invalid", "open"),
    ("orders", "outside", "open"),
    ("orders", "sideways", "open"),
)


def local(stem: str) -> str:
    return str((HERE / f"{stem}.spock").relative_to(ROOT))


def proofs() -> None:
    runner = lane(MODULES)
    cases = (
        *((local(stem), model, truth) for stem, model, truth, _ in IMPORTS),
        *COHORT,
        *((local(stem), model, truth) for stem, model, truth in CONTROL),
    )
    for index, (entry, model, expected) in enumerate(cases):
        result = decide(runner, runner.out / str(index), entry, model)
        print(f"{entry} {model}: {result}", flush=True)
        if result != expected:
            raise SystemExit(f"{entry} {model}: expected {expected}, got {result}")


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        engine(Path(sys.argv[2]).resolve(), (
            *((local(stem), model, truth, stock) for stem, model, truth, stock in IMPORTS),
            (local("selection"), "no_rollback", "true", "ok"),
            (local("selection"), "mixed", "unsupported", "ok"),
        ))
    else:
        proofs()
