"""Unsigned #577 candidate. Reject drift, never grant statement approval."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
POLICY = HERE.parents[2] / "ci/experimental/f0029/b0-review.json"
GATE = "F0029.RustSearch.Run.verified"
READING = "F0029.RustSearch.Run.sourceReading"
SURFACE = {"F0029.B0.V1.Certifies.source", "F0029.B0.V1.Certifies.agrees", READING}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def inventory(rows: list) -> dict:
    require(len(rows) == len(dict(rows)) == 9, "unexpected, duplicate or missing statement")
    result = {}
    for name, entries in rows:
        require(entries and len(entries) == len(dict(entries)) and name in dict(entries),
                f"{name}: missing root or repeated declaration")
        modules = sorted({m for _, m in entries})
        require(not any((n + ".").startswith(("Pipeline.Surface.Verify.", "Pipeline.Surface.Tr."))
                        for pair in entries for n in pair), f"{name}: legacy dependency")
        if name in SURFACE:
            for decl, module in entries:
                require(not module.startswith(("Pipeline.", "B0V1Kernel", "B0V1Translation",
                                               "B0V1Source", "B0Schedule", "B0Evidence"))
                        and not decl.startswith(("F0029.B0.V1.Derived", "F0029.B0.V1.Attached",
                                                 "F0029.B0.V1.CheckedPacket", "F0029.B0.V1.components",
                                                 "F0029.B0.V1.sourceOK", "F0029.RustSearch.RowEvidence")),
                        f"{name}: unexpected proof-side dependency {decl}")
        digest = sha256(json.dumps(entries, separators=(",", ":")).encode()).hexdigest()
        result[name] = dict(declarations=len(entries), owners=modules, sha256=digest)
    require({GATE, *SURFACE} <= result.keys(), "missing public reading")
    return result


def check(policy: dict, rows: list) -> None:
    require(policy.get("status") == "unsigned" and set(policy) == {"status", "pending"},
            "review candidate has no activation authority")
    require(len(policy["pending"]) == 9, "missing pending statements")
    observed = inventory(rows)
    require(observed == policy["pending"], "candidate dependency drift")


def main(root: Path) -> None:
    policy = json.loads(POLICY.read_bytes())
    for model in ("b0_safe", "b0_bad"):
        rows = json.loads((root / ("audit-" + model) / "b0-review.json").read_bytes())
        check(policy, rows)
        print(model, "matched nine unsigned statement inventories")
    for label, altered, trial, expected in [
        ("missing pending", dict(policy, pending={}), rows, "missing pending"),
        ("premature activation", dict(policy, status="active"), rows, "no activation authority"),
        ("missing endpoint", policy, rows[:-1], "missing statement"),
        ("proof premise", policy, [[n, xs + [["F0029.B0.V1.Derived", "B0V1Translation"]]]
                                  if n == READING else [n, xs] for n, xs in rows], "proof-side"),
        ("new dependency", policy, [[n, xs + [["Other", "Other"]]] if n == GATE else [n, xs]
                                    for n, xs in rows], "dependency drift"),
    ]:
        try:
            check(altered, trial)
        except ValueError as error:
            require(expected in str(error), f"{label}: unexpected refusal {error}")
            print("rejected", label)
        else:
            raise ValueError(f"accepted {label}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
