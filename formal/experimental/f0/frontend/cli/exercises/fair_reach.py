"""Installed, audited answers for the root fair existential (from PR 970)."""
from __future__ import annotations

from typing import TYPE_CHECKING

from exercise import BESIDE, CONSENT, FAIR

if TYPE_CHECKING:
    from exercise import Exercise


def fair_reach(exercise: Exercise) -> None:
    from test_corpus import corpus

    def checked(source: str, model: str, holds: bool, bound: int | None, strong: list[bool]) -> None:
        ordinary = exercise.report(source, model)
        assert not ordinary.get("unchecked"), ordinary
        assert ordinary["outcome"]["kind"] == ("ok" if holds else "property"), ordinary
        args = (CONSENT,) if model == "unfair_parking" else ()
        result = exercise.run(source, model, "verified-full" if holds else "refuted", *args,
                              room=(), keep_receipt=True)
        corpus["shaped"](result)
        if source == FAIR:
            corpus["parity"]((source, model), result)
        proof = result["fair_reach"]
        assert proof["holds"] is holds and proof["strong"] == strong, result
        assert proof["bound"] == ("unbounded" if bound is None else {"within": bound}), result
        assert proof["property"] == dict(position=4 if source == FAIR or source == pair else 3, index=0)
        if not holds:
            expect = [["expect", 5]] if model == "unfair_parking" else []
            assert result["scope"]["omitted"] == expect, result

    pair = "ci/language_pairs/last/continuation.spock"
    checked(FAIR, "fair", True, 1, [False, False])
    checked(FAIR, "unfair_parking", False, None, [False, False])
    for stem, bound in [("extendible", None), ("prompt", 1)]:
        checked(pair, stem + "_ok", True, bound, [False])
        checked(pair, stem + "_bad", False, bound, [False])

    # Shrink only the unrelated queue for the controls that fall back to safety.
    small = exercise.mutate("small-reach.spock", "formal/experimental/f0/frontend/v11_branch/symbolic/controls.spock",
                            ("self.go(2), self.go(4)", "self.go(2)"))
    path = str(exercise.home / small)
    checked(path, "unfair", False, None, [False, True])
    checked(path, "released", True, None, [False])
    checked(path, "start_goal", True, 0, [False, True])

    for name, change in [("horizon", "['bound'] = {'within': 0}"),
                         ("strength", "['strong'][0] = True"),
                         ("occurrence", "['property']['position'] = 3"),
                         ("duties", "['settings'].pop(0)")]:
        # Even changing both copies cannot change the request sent by Rust.
        edit = f"result['fair_reach']{change}; result['receipt']['fair_reach']{change}"
        exercise.tampered(name, edit, "fair reachability drift", FAIR, "fair")

    exercise.tampered("missing receipt", "del result['receipt']", "no receipt", FAIR, "fair")
    exercise.tampered("stale fair result", "result['receipt']['request'] = '0' * 64",
                      "stale receipt", FAIR, "fair")
    exercise.tampered("wrong target", "result['failure']['propertyFalse']['index'] = 1",
                      "fair reachability scope drift", FAIR, "unfair_parking")

    # The engine sees the failed requests even when the proof search
    # cannot establish a refutation. Check both before trying safety.
    for model in ("partial", "zero"):
        request = exercise.sent(path, model)
        assert request["fair_reach"]["holds"] is False, request.get("fair_reach")

    # A short bound and an extra trapped initial state both defeat the
    # proposed witness. Neither search failure constitutes a refutation.
    for source, model in [(path, "partial"), (path, "zero"), (BESIDE, "one_open")]:
        result = exercise.run(source, model, "verified-projected", CONSENT, room=())
        assert "fair_reach" not in result and "properties" in dict(result["scope"]["omitted"]), result
