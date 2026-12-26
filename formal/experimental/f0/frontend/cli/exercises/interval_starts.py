from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def interval_starts(exercise: Exercise) -> None:
    """Check every initial choice, including an exceptional last value."""
    import check

    permits = "formal/experimental/f0/frontend/v11_sym/auto/development/permits.spock"
    valid = exercise.run(permits, "valid", "verified-full", room=())
    assert valid["engine"] == "induction", valid

    # Only the last initial state violates restricted. No transition is needed.
    bad = exercise.mutate("bad_start.spock", permits, ("{2 -> false}", "{2 -> true}"))
    failed = exercise.run(bad, "valid", "refuted", cwd=exercise.home, room=())
    assert failed["states"] == 1 and "predicateFalse" in failed["failure"], failed

    # Increasing the number of initial values should not multiply proof obligations.
    # Use only the declared invariant and replay the larger certificate.
    source = "formal/experimental/f0/frontend/cli/interval_starts.spock"
    sizes = []
    for width in (12000, 16384):
        file = exercise.mutate(f"offsets{width}.spock", source, ("0..16384", f"0..{width}"))
        request = exercise.sent(file, "offsets", cwd=exercise.home)
        job = exercise.home / f"starts{width}"
        job.mkdir()
        inputs = check.stage(job, request)
        check.propose(exercise.lean, exercise.lib, job, inputs)
        cert = json.loads((job / "sym.json").read_bytes())
        sizes.append((len(cert["startSubs"]), sum(len(parts) for _, (_, parts) in cert["startParts"])))
    assert sizes[0] == sizes[1], sizes
    check.prove(exercise.lean, exercise.lib, job, inputs)
    checked = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert checked["status"] == "verified-full" and checked["engine"] == "induction", checked
    assert checked["receipt"]["invariants"] == "declared", checked
