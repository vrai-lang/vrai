"""The same temporal duty with a single state or step constraint."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def single_constraints(exercise: Exercise) -> None:
    from exercise import ROOT, broken, within

    source = "ci/language_pairs/first/admitted.spock"
    for key in ("constraints", "step_constraints"):
        first = "small" if key == "constraints" else "stays_small"
        edits = [
            ("constraints = [State::small]", f"{key} = State::{first}"),
            ("constraints = [State::includes_two]", f"{key} = State::includes_two"),
        ]
        if key == "step_constraints":
            # Judge the target. Judging the source would admit the first jump to 2.
            edits.append(("fn includes_two(self) -> Bool { self.n <= 2 }",
                          "fn stays_small(self, t: State) -> Bool { t.n < 2 }\n"
                          "    fn includes_two(self, t: State) -> Bool { t.n <= 2 }"))
        path = exercise.mutate(f"single_{key}.spock", source, *edits)
        for model, status in [("admitted_ok", "verified-full-constrained"), ("admitted_bad", "refuted")]:
            ordinary = exercise.report(str(exercise.home / path), model)
            expected = dict(kind="property", name="State::safe") if status == "refuted" else dict(kind="ok")
            assert ordinary["outcome"] == expected and not ordinary["unchecked"], ordinary
            result = exercise.run(path, model, status, cwd=exercise.home, room=())
            assert result["scope"] == dict(constraints=[[key, 2]], omitted=[], pending=[]), result
            assert within(result) == [("live", True)], result
            if status == "refuted":
                assert result["failure"] == broken(3) and {"n": 2} in result["confined"]["lasso"]["states"], result

    # This unbracketed path used to be a refusal control in v11.
    stepped = (ROOT / "formal/experimental/f0/frontend/v11/controls/stepped.spock").read_text()
    rising = exercise.home / "single_rising.spock"
    rising.write_text(stepped.replace("[State::rises]", "State::rises"))
    ordinary = exercise.report(str(rising), "rising")
    assert ordinary["outcome"] == {"kind": "ok"} and not ordinary["unchecked"], ordinary
    proof = exercise.run(str(rising), "rising", "verified-full-constrained", room=())
    assert proof["scope"] == dict(constraints=[["step_constraints", 3]], omitted=[], pending=[]), proof
