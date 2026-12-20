"""G2 acceptance check only. Compare two retained runs on the same frozen inputs."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from cohort import rescore, summarize
from driver import digest, encode, require


def report(root: Path, inventory: dict, index: int, row: dict) -> dict:
    raw = (root / f"{index:02}.stdout").read_bytes()
    require(digest(raw) == row["stdout_sha256"], f"{index}: stdout changed after rescore")
    result = json.loads(raw)
    tools = result["evidence"]["identity"]["tools"]
    require(tools["exporter"] == inventory["exporter_sha256"] and tools["spock"] == inventory["cli_sha256"],
            f"{index}: exporter or CLI differs from its capture")
    return result


def compare(before: Path, after: Path) -> dict:
    left, right = (json.loads((p / "inventory.json").read_bytes()) for p in (before, after))
    require(all(left[k] == right[k] for k in ("corpus", "cases", "manifest_sha256")), "different inputs")
    with TemporaryDirectory() as scratch:
        old = rescore(before, Path(scratch) / "old")
        new = rescore(after, Path(scratch) / "new")
    base, run = summarize(old), summarize(new)
    require(not base["infrastructure"] and not run["infrastructure"], "invalid evidence")
    # The original pre-retry captures have no attempt ledger. Keep their
    # adoption gate separate from repeat runs of the automatic policy.
    adoption = all("attempts" not in row for row in old)
    require((adoption and base["automated"] == 17 or all("attempts" in row for row in old))
            and all("attempts" in row for row in new), "unexpected or mixed baseline")
    gained = []
    for i, (a, b) in enumerate(zip(old, new, strict=True), 1):
        previous, current = report(before, left, i, a), report(after, right, i, b)
        require(a["graph"] == b["graph"] and a["invocation"] != b["invocation"],
                f"{i}: changed graph or reused invocation")
        for field in ("mandatory", "claims"):
            require([r["subject"] for r in previous["evidence"][field]] ==
                    [r["subject"] for r in current["evidence"][field]], f"{i}: changed {field}")
        if adoption and a["exit"] == 15 and b["exit"] == 0:
            require(b["method"] == "induction", f"{i}: unexpected method")
            gained.append(i)
        else:
            for field in ("conclusion", "method", "claims", "mandatory"):
                require(encode(previous["evidence"][field]) == encode(current["evidence"][field]),
                        f"{i}: changed {field}")
            require(encode(previous["artifact"]) == encode(current["artifact"]),
                    f"{i}: changed closure or replay")
        if not adoption:
            require(len(a["attempts"]) == len(b["attempts"]) and a.get("retry_skipped") == b.get("retry_skipped"),
                    f"{i}: changed retry policy")
        elif a["exit"] != 15:
            require(len(b["attempts"]) == 1, f"{i}: retried a settled verdict")
        elif a["reason"].startswith("initial frontier"):
            require(b["retry_skipped"] == "initial frontier", f"{i}: initial cap retry")
        elif "constraints" in a["checks"]:
            require(b["retry_skipped"] == "constraints", f"{i}: constraint retry")
        else:
            require(len(b["attempts"]) == 2 and b["attempts"][0]["diagnostic"] == a["reason"],
                    f"{i}: missing or changed successor stop")
    if adoption:
        require(gained == [14, 21, 24] and run["automated"] == 20 and
                run["retries"] == {"safe": 3, "unsupported": 18}, "expected three additional receipts")
    return dict(corpus=right["corpus"], additional=gained, unchanged=len(new) - len(gained), totals=run,
                exporter_changed=left["exporter_sha256"] != right["exporter_sha256"],
                seconds_per_gain=round((run["total_seconds"] - base["total_seconds"]) / len(gained), 3)
                if gained else None,
                max_delay_seconds=round(max(b["wall_seconds"] - a["wall_seconds"]
                                             for a, b in zip(old, new, strict=True)), 3))


if __name__ == "__main__":
    print(json.dumps(compare(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
