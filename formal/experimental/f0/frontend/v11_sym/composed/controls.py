"""Spock is the independent comparison. An unsuccessful induction refutes nothing."""
from pathlib import Path
import shutil
import sys

from composed import HERE, Tools, check


def rejected(tools: Tools, job: Path, donor: Path, model: str) -> None:
    """A certificate from the good model must fail a kernel check against the broken one."""
    shutil.copyfile(donor / "cert.json", job / "cert.json")
    try:
        tools.prove(job, model)
    except check.Refusal as error:
        log = (job / "Replay.log").read_text()
        assert str(error) == "Replay failed" and "(kernel)" in log, (model, error, log[:1200])
        print(f"kernel rejected transferred certificate for {model}", flush=True)
        return
    raise AssertionError(f"accepted transferred certificate for {model}")


def controls(tools: Tools) -> None:
    for name, model, states, copies, handlers, steps, constraints, requests in (
        ("dial", "roundtrip", 12000, 2, [], None, [], 0),
        ("dial", "checked", 12000, 2, [], 3, [], 0),
        ("clock", "running", 11001, 0, ["Pulse"], 4, [["constraints", 5]], 0),
        ("meter", "climbs", 13001, 1, [], 3, [], 1),
    ):
        row = tools.attempt(tools.out / model, HERE / f"{name}.spock", model)
        assert row["engine"] == "ok" and row["distinct"] == states and "open" not in row, row
        assert row["omitted"] == [] and row["constraints"] == constraints, row
        assert row["handlers"] == handlers and len(row["instances"]) == copies, row
        assert row["step_properties"] == steps and row["requests"] == requests, row
    for name, model, donor, failure in (
        ("dial", "overshoot", "roundtrip", "invariant"),
        ("dial", "reversal", "checked", "step_property"),
        ("clock", "stalled", "running", "invariant"),
        ("meter", "static_level", "climbs", "step_property"),
    ):
        job = tools.out / model
        row = tools.attempt(job, HERE / f"{name}.spock", model)
        assert row["engine"] == failure and "open" in row, row
        rejected(tools, job, tools.out / donor, model)

    # Same entry, model and function signatures, different imported definition.
    changed = tools.out / "changed"
    changed.mkdir()
    shutil.copyfile(HERE / "dial.spock", changed / "dial.spock")
    helper = (HERE / "dispatch.spock").read_text()
    (changed / "dispatch.spock").write_text(helper.replace("if test", "if !test"))
    job = tools.out / "swapped"
    row = tools.attempt(job, changed / "dial.spock", "roundtrip")
    assert row["engine"] == "invariant" and "open" in row, row
    rejected(tools, job, tools.out / "roundtrip", "roundtrip")


if __name__ == "__main__":
    controls(Tools(*(Path(x).resolve() for x in sys.argv[1:])))
