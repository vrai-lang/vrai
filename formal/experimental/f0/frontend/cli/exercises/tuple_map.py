"""Map keys take the names bound by a pattern in source order."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def tuple_map(exercise: Exercise) -> None:
    source = "ci/language_coverage/tuple_map.spock"
    for suffix, status in (("ok", "verified-full"), ("bad", "refuted")):
        exercise.run(source, "mapped_" + suffix, status, room=())

    # Two different input tuples project to one key. A duplicate map entry
    # would fault. The last binder and captured state must survive rebinding.
    projected = exercise.mutate("projected_keys.spock", source,
        ("x + self.n for (x, y) in {(1, 3), (2, 4)}", "y - x + self.n for (x, _) in {(1, 7), (1, 8)}, y in {3, 4}"),
        ("<= 2", "<= 3"))
    for suffix, status in (("ok", "verified-full"), ("bad", "refuted")):
        exercise.run(projected, "mapped_" + suffix, status, cwd=exercise.home, room=())

    # The source reader must check the order independently of Rust lowering.
    invalid = exercise.mutate("reordered_key.spock", source, ("(x, y) ->", "(y, x) ->"))
    request = dict(graph=exercise.graph(invalid, exercise.home), model="mapped_ok", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "table key" in result["reason"], result
