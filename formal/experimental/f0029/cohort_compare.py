"""G2 acceptance check only. Compare two retained runs on the same frozen inputs."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from cohort import rescore, summarize
from driver import encode, require


def read(root: Path, filename: str) -> dict:
    return json.loads((root / filename).read_bytes())


def compare(before: Path, after: Path) -> dict:
    left, right = (read(p, "inventory.json") for p in (before, after))
    require(all(left[k] == right[k] for k in ("corpus", "cases", "manifest_sha256", "exporter_sha256")),
            "different inputs or exporter")
    with TemporaryDirectory() as scratch:
        old = rescore(before, Path(scratch) / "old")
        new = rescore(after, Path(scratch) / "new")
    base, run = summarize(old), summarize(new)
    require(base["automated"] == 17 and not base["infrastructure"] and not run["infrastructure"],
            "unexpected baseline or invalid evidence")
    gained = []
    for i, (a, b) in enumerate(zip(old, new, strict=True), 1):
        previous, current = (read(p, f"{i:02}.stdout") for p in (before, after))
        require(a["graph"] == b["graph"] and a["invocation"] != b["invocation"],
                f"{i}: changed graph or reused invocation")
        for field in ("mandatory", "claims"):
            require([r["subject"] for r in previous["evidence"][field]] ==
                    [r["subject"] for r in current["evidence"][field]], f"{i}: changed {field}")
        if a["exit"] == 15 and b["exit"] == 0:
            require(b["method"] == "induction", f"{i}: unexpected method")
            gained.append(i)
        else:
            for field in ("conclusion", "method", "claims", "mandatory"):
                require(encode(previous["evidence"][field]) == encode(current["evidence"][field]),
                        f"{i}: changed {field}")
            require(encode(previous["artifact"]) == encode(current["artifact"]),
                    f"{i}: changed closure or replay")
        if a["exit"] != 15:
            require(len(b["attempts"]) == 1, f"{i}: retried a settled verdict")
        elif a["reason"].startswith("initial frontier"):
            require(b["retry_skipped"] == "initial frontier", f"{i}: initial cap retry")
        elif "constraints" in a["checks"]:
            require(b["retry_skipped"] == "constraints", f"{i}: constraint retry")
        else:
            require(len(b["attempts"]) == 2 and b["attempts"][0]["diagnostic"] == a["reason"],
                    f"{i}: missing or changed successor stop")
    require(gained == [14, 21, 24] and run["automated"] == 20 and
            run["retries"] == {"safe": 3, "unsupported": 18}, "expected three additional receipts")
    return dict(corpus=right["corpus"], additional=gained, totals=run,
                seconds_per_gain=round((run["total_seconds"] - base["total_seconds"]) / len(gained), 3),
                max_delay_seconds=round(max(b["wall_seconds"] - a["wall_seconds"]
                                             for a, b in zip(old, new, strict=True)), 3))


if __name__ == "__main__":
    print(json.dumps(compare(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
