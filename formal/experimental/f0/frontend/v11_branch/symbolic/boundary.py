"""Check branching witnesses whose final moves can leave the inductive shape."""
from __future__ import annotations

import sys
from pathlib import Path

from choices import LIBRARY, batch
from run import HERE, Lane, lane

MODULES = (*LIBRARY, HERE / "Boundary.lean", HERE / "BoundaryCheck.lean")


def prove(runner: Lane, directory: Path, entry: str, model: str) -> int:
    return batch(runner, directory, entry, model, module="Boundary", namespace="Boundary",
                 coverage="Boundary.covers", witnesses="LocalChoices.supports_sound")


if __name__ == "__main__":
    driver = lane(MODULES)
    source, selection = sys.argv[5:]
    print(source, selection, prove(driver, driver.out / "proof", source, selection) or "open")
