"""A bare atom type requests the same orbit proof as a one-element list."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def singleton_symmetry(exercise: Exercise) -> None:
    from exercise import CONSENT, SLOT

    source = "ci/language_pairs/last/atoms.spock"
    bare = exercise.mutate("bare_symmetry.spock", source, ("symmetry = [Seat]", "symmetry = Seat"))
    for path in (str(exercise.home / bare), source):
        for model, status in (("orbit_ok", "verified-full"), ("orbit_bad", "refuted")):
            stock = exercise.report(path, model)
            broken = status == "refuted"
            expected = dict(kind="invariant", name="State::fits") if broken else dict(kind="ok")
            assert stock["outcome"] == expected and not stock["unchecked"], stock
            result = exercise.run(path, model, status, CONSENT, room=(), keep_receipt=True)
            assert result["receipt"]["statement"] == "OrbitStatementV11.Claim", result
            assert result["engine"] == "finite", result
            if broken:
                assert [len(step["state"]["occupied"]) for step in stock["trace"]] == [0, 1, 2], stock
                assert result["symmetry"] == dict(position=5, type="Seat"), result
                assert result["failure"] == SLOT and result["states"] == 3, result
                assert result["scope"] == dict(omitted=[], constraints=[], pending=[]), result
            else:
                # The empty set and both singleton seats, including the renamed representative.
                assert result["symmetry"] == dict(position=5, type="Seat", states=3), result
