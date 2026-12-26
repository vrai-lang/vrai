"""Load a broad symbolic step and check the group selected by its root."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def step_data(exercise: Exercise) -> None:
    import check

    job, inputs = exercise.job("broad-step", "spock/specs/simple.spock", "five", engine={"large": True})
    path = job / "sym.json"
    cert = json.loads(path.read_bytes())
    # As in the proposer kernel controls, 65,536 distinct holes defeat compiler sharing.
    # The root asks for the first group beyond the table.
    cert["step"][2] = [8, 256]
    cert["step"][3] = [[[8, 0], [[8, 256 * i + j] for j in range(256)]] for i in range(256)]
    cert["stepParts"] = [[0, [256, [[0, 256]]]]]
    path.write_text(json.dumps(cert))
    try:
        check.prove(exercise.lean, exercise.lib, job, inputs)
    except check.Refusal as error:
        failed = str(error).removesuffix(" failed")
        assert (job / "Subject.olean").exists(), (error, (job / "Subject.log").read_text()[:500])
        assert failed.startswith("Part") and "stepRun" in (job / f"{failed}.lean").read_text(), error
        assert "(kernel)" in (job / f"{failed}.log").read_text(), error
    else:
        raise AssertionError("a reference past the last certificate group was accepted")
