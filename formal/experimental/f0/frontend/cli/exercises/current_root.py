"""An entry and its sibling import in the caller's current directory."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def current_root(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    home = ROOT / "ci/language_coverage"
    exercise.run("imported.spock", "below_ok", "verified-full", cwd=home, room=())
    bad = exercise.run("imported.spock", "below_bad", "refuted", cwd=home, room=())
    assert bad["states"] == 2 and bad["failure"] == SLOT, bad

    # The relative filename must still correspond to the declared module.
    graph = exercise.graph("imported.spock", home)
    assert graph["root"] == "." and graph["files"][1]["path"] == "bounds.spock", graph
    graph["files"][1]["path"] = "other/bounds.spock"
    result = exercise.finite(dict(graph=graph, model="below_ok", consent=False, limit=10000))
    assert result["status"] == "unverified" and "module path" in result["reason"], result
