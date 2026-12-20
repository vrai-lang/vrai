"""Run just the assigned pairs. Publish only re-scorable, sanitized evidence."""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import re

from hosted_install import hosted, lean_binary, receipt, unpack, verify
from hosted_plan import cohorts
from inventory import Identity, ROOT, canonical, require, sha256
from rows import Outcome, Verdict
from run import RUST_MAX_DISTINCT, RUST_WALL, check_sources, extract, run_one, score_rust
from strict import score_strict
from strict_run import COMMAND, STRICT_WALL, installation

LIMITS = {"strict": STRICT_WALL, "rust": RUST_WALL}
HOST_PATH = re.compile(r"/(?:home|Users|private|tmp|var/(?:tmp|folders)|opt/hostedtoolcache|mnt|root)/")
CREDENTIAL = re.compile(r"(?i)\b(?:bearer\s+\S+|(?:\w*(?:token|password|secret|_key))\s*[:=]\s*\S+"
                        r"|gh[pousr]_[A-Za-z0-9]{20,}|github_pat_\w+)")


def public(text: str) -> str:
    require(not HOST_PATH.search(text) and not CREDENTIAL.search(text), "unsafe evidence, refusing publication")
    return text


def sanitize(raw: str, work: Path) -> str:
    for old, replacement in [(work, "$WORK"), (ROOT, "$REPO"), (Path.home(), "$HOME")]:
        raw = raw.replace(str(old), replacement)
    raw = re.sub(r"""/tmp/[^/\s"'\\]+""", "$TMP", raw)
    return public(raw)


@dataclass(frozen=True)
class Answer:
    outcome: Outcome
    verdict: Verdict | None
    failing: str | None
    requests: dict
    detail: str


def score(identity: Identity, path: str, attempt: dict, data: bytes, build: dict) -> Answer:
    if path == "rust":
        return Answer(*score_rust(identity, attempt, data))
    result = score_strict(identity.requests, identity.entry, identity.model, attempt["exit"],
                          attempt["timed_out"], data, STRICT_WALL, build["pins"])
    if result.verdict is not None:
        setup = json.loads(data)["evidence"]["identity"]["certification"]
        require(isinstance(setup, dict) and setup.get("toolchain") == build["build_txt_sha256"],
                "certificate from another toolchain")
    return Answer(result.outcome, result.verdict, result.failing, result.requests, result.detail)


def commands(identity: Identity) -> dict[str, list[str]]:
    entry = "$SRC/" + identity.entry
    return {"strict": ["$INSTALL/spock", *COMMAND, entry, "--model", identity.model],
            "rust": ["$INSTALL/spock", "check", "--json", "--no-cache", "--ignore-expect", "--workers", "1",
                     "--max-distinct", str(RUST_MAX_DISTINCT), "--model", identity.model, entry]}


def measured(wall: float, peak: int) -> None:
    require(type(wall) in (float, int) and math.isfinite(wall) and wall >= 0 and type(peak) is int and peak >= 0,
            "invalid measurement")


def replay(identity: Identity, path: str, attempt: dict, build: dict) -> Answer:
    require(set(attempt) == {"command", "exit", "timed_out", "wall_s", "peak_bytes", "stdout", "stderr",
                             "stdout_sha256", "stderr_sha256", "limit_s"}, "unexpected attempt fields")
    require(attempt["command"] == commands(identity)[path] and attempt["limit_s"] == LIMITS[path],
            "wrong command or budget")
    measured(attempt["wall_s"], attempt["peak_bytes"])
    require(type(attempt["timed_out"]) is bool and
            (attempt["exit"] is None if attempt["timed_out"] else type(attempt["exit"]) is int),
            "invalid exit or timeout")
    for stream in ("stdout", "stderr"):
        require(sha256(public(attempt[stream]).encode()) == attempt[stream + "_sha256"], "stream digest mismatch")
    return score(identity, path, attempt, attempt["stdout"].encode(), build)


def capture(identity: Identity, path: str, source: Path, work: Path, build: dict) -> dict:
    hosted()
    root = work / "install"
    args = commands(identity)[path]
    cmd = [part.replace("$INSTALL", str(root)).replace("$SRC", str(source)) for part in args]
    check_sources(source, identity)
    code, timed_out, wall, peak = run_one(cmd, LIMITS[path], work, path)
    check_sources(source, identity)
    require(installation(root) == {k: build[k] for k in ("pins", "built_from", "build_txt_sha256")},
            "installation changed during attempt")
    attempt = {"command": args, "exit": code, "timed_out": timed_out, "wall_s": round(wall, 3),
               "peak_bytes": peak, "limit_s": LIMITS[path]}
    raw = (work / f"{path}.stdout").read_bytes()
    before = score(identity, path, attempt, raw, build)
    for stream in ("stdout", "stderr"):
        text = (work / f"{path}.{stream}").read_bytes().decode()
        attempt[stream] = sanitize(text, work)
        attempt[stream + "_sha256"] = sha256(attempt[stream].encode())
    after = replay(identity, path, attempt, build)
    require((before.outcome, before.verdict, before.failing, before.requests) ==
            (after.outcome, after.verdict, after.failing, after.requests), "sanitization changed a result")
    return attempt


def shard(work: Path, slot: int, expected: str) -> None:
    build = receipt(work / "receipt.json", expected)
    layout = build["plan"]["shards"]
    require(0 <= slot < len(layout), "shard outside plan")
    root = work / "install"
    unpack(work / "install.tar", root, build["archive"])
    compiler = lean_binary()

    def check() -> None:
        require(verify(root, build["session"]["revision"], compiler) == build["installation"],
                "installed identity differs from build")

    check()
    groups = cohorts()
    sources = {}
    rows = []
    for name, key in layout[slot]:
        inv = groups[name].inventory
        if name not in sources:
            sources[name] = extract(inv, work / name)
        identity = next(i for i in inv.identities if i.key == key)
        attempts = {p: capture(identity, p, sources[name], work, build["installation"]) for p in LIMITS}
        rows.append({"snapshot": name, "identity": key, "source": identity.source_sha256, **attempts})
        print(f"shard {slot}: {len(rows)}/{len(layout[slot])}", flush=True)
    check()
    record = canonical({"receipt": expected, "slot": slot, "rows": rows})
    public(record.decode())
    (work / f"shard-{slot}.json").write_bytes(record)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as outputs:
        print("digest=" + sha256(record), file=outputs)


if __name__ == "__main__":
    hosted()
    shard(Path(os.environ["RUNNER_TEMP"]) / "strict", int(os.environ["SLOT"]), os.environ["RECEIPT"])
