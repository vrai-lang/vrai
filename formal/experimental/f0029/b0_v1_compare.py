"""Read-only measurements on retained identical packets. Never invoke a provider."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def runs(path: Path, leaves: list[str]) -> list[list[dict]]:
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    require(len(rows) == 2 * len(leaves) and
            [r["leaf"] for r in rows] == [n + ".lean" for n in leaves] * 2,
            "expected one measured proof per packet, in order")
    require(all(r["exit"] == 0 and r["mode"] == "direct" and r["stop_reason"] is None
                and r["peak_bytes"] > 0 and r["wall"] > 0 and not r["fault"] for r in rows),
            "incomplete or failed verification")
    return [rows[:len(leaves)], rows[len(leaves):]]


def measure(rows: list[dict], size: int) -> dict:
    return dict(guard_wall_s=round(sum(r["wall"] for r in rows), 3),
                cpu_s=round(sum(r["cpu"] for r in rows), 3),
                peak_bytes=max(r["peak_bytes"] for r in rows), claim_bytes=size)


def compare(root: Path) -> None:
    source = runs(root / "source.jsonl", ["B0V1Select", "B0V1Kernel", "RustSearchVerify", "B0V1Audit"])
    plan = json.loads((root / "legacy/checker/front/b0/plan.json").read_bytes())["local"]
    legacy = runs(root / "reference.jsonl", ["RustSearchReadiness", *plan, "RustSearchVerify"])
    for i, model in enumerate(("b0_safe", "b0_bad")):
        report = json.loads((root / "reports" / (model + ".json")).read_bytes())
        claim = report["claim"]
        digest = claim["input"]
        left, right = (root / name / digest for name in ("proofs", "reference"))
        packet = (left / "rust-run.json").read_bytes()
        require(packet == (right / "rust-run.json").read_bytes() and
                sha256(packet).hexdigest() == report["order"]["packet_sha256"] == digest,
                "comparison needs identical packet bytes")
        reading = (left / "verified.json").read_bytes()
        require(reading == (right / "verified.json").read_bytes() == (left / "proposal.json").read_bytes()
                and reading == (right / "proposal.json").read_bytes(), "result or proposal differs")
        old = (right / "legacy-claim.json").read_bytes()
        result = json.loads(reading)
        require(result["model"] == model and result["run"] == report["invocation"] and
                json.loads(old) == dict(schema="vrai.rust-search-claim/1", input=digest, **result) and
                claim == dict(schema="vrai.rust-search-claim/2", contract="vrai.b0-source/1",
                              input=digest, **result), "claim identity or schema differs")
        # The CLI parses the v2 claim into a report. Re-encode with the
        # installed writer's compact JSON separators for a wire-size comparison.
        new_size = len(json.dumps(claim, separators=(",", ":")).encode())
        print(json.dumps(dict(model=model, packet=digest, verified_bytes=len(reading),
                              source=measure(source[i], new_size), legacy=measure(legacy[i], len(old)))))


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
