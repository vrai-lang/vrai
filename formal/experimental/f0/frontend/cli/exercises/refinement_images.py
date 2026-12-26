from __future__ import annotations

from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def refinement_images(exercise: Exercise) -> None:
    """A computed record must fit the abstract state, even through a local binding."""
    def declared(graph: dict) -> dict:
        request = dict(graph=graph, model="two_procs", engine={"large": True},
                       limit=4200, consent=True)
        return check.attempt(exercise.lean, exercise.lib, request)

    for name, maps in [("peterson", ["as_lock"]), ("lock_hs", ["as_lock", "as_peterson"])]:
        found = declared(exercise.graph(f"spock/specs/{name}.spock"))
        assert (found["status"], found.get("engine")) == ("verified-full", "induction"), found
        assert found["receipt"]["invariants"] == "declared", found
        assert [r["map"][-1] for r in found["refinements"] if not r["open"]] == maps, found

    # Skip the lock release in the image. The concrete transition still occurs.
    (exercise.home / "images").mkdir()
    exercise.mutate("images/lock.spock", "spock/specs/lock.spock")
    path = exercise.mutate("images/peterson.spock", "spock/specs/peterson.spock", ("A4 => L2,", "A4 => L0,"))
    refused = declared(exercise.graph(path, exercise.home))
    assert refused["status"] == "unverified" and "a step that is none of the spec" in refused["reason"], refused
    report = exercise.report(str(exercise.home / path), "two_procs")
    assert report["outcome"] == dict(kind="step_property", name="refines lock::main via State::as_lock"), report
    counter = exercise.run(path, "two_procs", "refuted", cwd=exercise.home)
    assert counter["failure"] == {"refinementStep": {"position": 3, "index": 0}}, counter
