"""Bind the two numeric body proofs to fresh finite packets and both G2 captures."""

from __future__ import annotations

from pathlib import Path
import sys

from cohort_induction import installed_tools
from cohort_packet import verify_report
from driver import decode, digest, encode, require
from driver_cases import check, expect
from driver_report import report_for
from finite_cases import SPECS
from instance_readers import prepare


def stage(out: Path, captures: dict[str, Path], rows: list[dict], number: int, model: str,
          code: int, fresh: dict) -> None:
    verify_report(fresh)
    expect(fresh["strategy"], "finite")
    artifact = fresh["artifact"]
    expect(artifact["selection"], model)
    candidate = encode(artifact)
    if code == 0:
        expect(len(artifact["evidence"]["closure"]["states"]), 3)
    else:
        replay = artifact["evidence"]["failure"]
        expect(len(replay["trace"]), 5)
        expect(replay["reason"]["invariant"],
               dict(owner="State", member="no_lost_update", occurrence=0, slot=0))

    # Both captures must give the same graph, request and candidate. Receipts
    # belong to their respective tool identities and are checked separately.
    job = f"proof-current-{number:02}"
    directory = out / job
    surface = encode(artifact["surface"])
    expect((directory / "selection").read_text(), model)
    require((directory / "surface.json").read_bytes() == surface, "different exported graph")
    for snapshot, folder in captures.items():
        row, = (r for r in rows if r["snapshot"] == snapshot and r["number"] == number)
        expect((row["job"], row["entry"], row["model"], row["surface_sha256"]),
               (job, "specs/lost_update.spock", model, digest(surface)))
        raw = (folder / f"{number:02}.stdout").read_bytes()
        require(digest(raw) == row["stdout_sha256"], f"{snapshot} report changed after export")
        retained = report_for(raw, code, "lost_update.spock", model, "auto")
        verify_report(retained)
        require(encode(retained["artifact"]) == candidate, f"{snapshot} finite packet differs")
    (directory / "candidate.json").write_bytes(candidate)
    (directory / "finite.json").write_bytes(encode(fresh))


def main(installation: Path, current: Path, pinned: Path, out: Path) -> None:
    tools = installed_tools(installation)
    prepare(installation, current, pinned, out)
    rows = decode((out / "index.json").read_bytes())["cases"]
    for number, model, code in [(18, "one_proc", 0), (19, "two_procs", 1)]:
        report = check(installation / "spock", SPECS / "lost_update.spock", model, code)
        expect(report["evidence"]["identity"]["tools"], tools)
        stage(out, dict(current=current, pinned=pinned), rows, number, model, code, report)
    require(tools == installed_tools(installation), "installation changed during test")


if __name__ == "__main__":
    main(*(Path(arg) for arg in sys.argv[1:]))
