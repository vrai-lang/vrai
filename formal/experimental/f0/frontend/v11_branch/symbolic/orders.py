"""Check a batch of bounded existential witnesses and every step property."""
from __future__ import annotations

import sys
from pathlib import Path

from choices import LIBRARY, batch
from run import HERE, Lane, lane

MODULES = (*LIBRARY, HERE / "Boundary.lean", HERE / "RecordSteps.lean",
           HERE / "BoundedChoices.lean", HERE / "OrdersCheck.lean")


def prove(runner: Lane, directory: Path, entry: str, model: str) -> int:
    return batch(runner, directory, entry, model, module="Orders", namespace="Orders",
                 coverage="RecordSteps.covers", witnesses="BoundedChoices.witnesses_sound")


if __name__ == "__main__":
    driver = lane(MODULES)
    source, selection = sys.argv[5:]
    print(source, selection, prove(driver, driver.out / "proof", source, selection) or "open")
