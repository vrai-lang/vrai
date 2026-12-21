"""Run one inventory through the strict certified-run path of one installation, and score it.

    strict_run.py run INVENTORY INSTALL OUT [KEY ...]   one run per identity, serially; resumes in OUT
    strict_run.py score OUT PUBLISHED ROWS REPORT       rows and report from the retained output
    strict_run.py publish OUT PUBLISHED DEST            DEST: the run without host paths, rescored

INSTALL is a sealed installation: `spock`, `surface_ast_dump`, `build.txt`, `seal` and `checker/`,
built together. The scorer reads only retained output, and binds every report to the installation
that ran: the report's tool identity must equal the sha256 of `spock`, of `surface_ast_dump` and the
checker seal (the sha256 of `checker/manifest.json`), all read when the run starts and again when
it ends. PUBLISHED is a published results directory: its rust and certify rows are kept as they
are and only the certified_run rows are replaced, so the totals reconcile per snapshot and
snapshots are never pooled. The legacy flavor needs an installation that prints the in-tree
envelope; this host has none, so it is recorded as unavailable and never scored from a B3 run.

The CLI spawns the Lean checker itself, so a run cannot be routed through lane_lean.py. Runs are
serial and wait for the five-minute load average to drop under LOAD_LIMIT.
"""

from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
import re
import tarfile
import tempfile
import subprocess
import sys
import time
from typing import Any

from inventory import InventoryError, load, require, sha256, write
from rows import ANSWERS, Outcome, Row, RowError, RunPath, Stage, Status, Verdict, aggregate, parse, unrun
from run import extract, read_attempts, run_one
from strict import score_strict

STRICT_WALL = 2400  # seconds: above the CLI's own 600 s search and 1,200 s checker limits
LOAD_LIMIT = 14.0
HERE = Path(__file__).resolve().parent
LEGACY_REASON = ("no installation prints the in-tree strict envelope: it needs `certified-check` built by "
                 "formal/experimental/certified `build` (lake) beside a CLI built from the same commit, and "
                 "none exists on this host")
COMMAND = ("check", "--experimental-certified-run", "--experimental-require-certification")


def installation(install: Path) -> dict[str, Any]:
    """The pins and provenance of a sealed installation. Fails closed on any inconsistency."""
    for name in ("spock", "surface_ast_dump", "build.txt", "seal", "checker/manifest.json"):
        require((install / name).is_file(), f"{install} lacks {name}")
    seal = (install / "seal").read_text().split()[-1]
    manifest = sha256((install / "checker/manifest.json").read_bytes())
    require(seal == manifest, "the seal is not the digest of checker/manifest.json")
    commit = (install / "build.txt").read_text().splitlines()[0]
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "build.txt does not start with a commit")
    return {"pins": {"spock": sha256((install / "spock").read_bytes()),
                     "exporter": sha256((install / "surface_ast_dump").read_bytes()), "checker": seal},
            "built_from": commit, "build_txt_sha256": sha256((install / "build.txt").read_bytes())}


def load_5min() -> float:
    out = subprocess.run(["sysctl", "-n", "vm.loadavg"], capture_output=True, text=True, check=True).stdout
    return float(out.strip("{} \n").split()[1])


def wait_for_load() -> float:
    while (load5 := load_5min()) >= LOAD_LIMIT:
        time.sleep(30)
    return load5


def guard_peak(stderr: bytes) -> int:
    """The largest sampled peak the Lean guard printed on stderr, 0 when it printed none."""
    peaks = [0]
    for line in stderr.decode(errors="replace").splitlines():
        if line.startswith("{"):
            try:
                peaks.append(int(json.loads(line).get("aggregate_sampled_peak", 0)))
            except (ValueError, AttributeError, TypeError):
                pass
    return max(peaks)


def attempts(inventory_path: Path, install: Path, out: Path, only: set[str]) -> None:
    inv = load(inventory_path)
    meta = installation(install)
    out.mkdir(mode=0o700, exist_ok=True)
    manifest = {"snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": inv.digest(),
                "identities": len(inv.identities), "strict_flavor": "b3", "strict_pins": meta["pins"],
                "built_from": meta["built_from"], "build_txt_sha256": meta["build_txt_sha256"],
                "install": str(install), "command": list(COMMAND),
                "budgets": {"wall_s": STRICT_WALL, "load_limit": LOAD_LIMIT, "serial": True,
                            "limits": "the CLI's own: 600 s search, 1,200 s checker"},
                "legacy": {"status": "unavailable", "reason": LEGACY_REASON},
                "harness_sha256": {n: sha256((HERE / n).read_bytes()) for n in
                                   ("inventory.py", "rows.py", "run.py", "strict.py", "strict_run.py")}}
    stored = out / "manifest.json"
    if stored.exists():
        old = json.loads(stored.read_text())
        require({k: v for k, v in old.items() if k != "harness_sha256"} ==
                {k: v for k, v in manifest.items() if k != "harness_sha256"}, "OUT holds a run of another setup")
    else:
        stored.write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    root = extract(inv, out / "src") if not (out / "src").exists() else out / "src" / "spock"
    output = out / "output"
    output.mkdir(exist_ok=True)
    done = {a["identity"] for a in read_attempts(out)}
    selected = [i for i in inv.identities if not only or i.key in only]
    require(not only or len(selected) == len(only), "an identity to run is not in the inventory")
    with (out / "attempts.jsonl").open("a") as stream:
        for index, identity in enumerate(selected, 1):
            if identity.key in done:
                continue
            require(installation(install) == meta, "the installation changed during the run")
            load5 = wait_for_load()
            stem = f"{inv.identities.index(identity):03}-certified_run"
            command = [str(install / "spock"), *COMMAND, str(root / identity.entry), "--model", identity.model]
            tries = 0
            while True:
                tries += 1
                code, timed_out, seconds, peak = run_one(command, STRICT_WALL, output, stem)
                data = (output / f"{stem}.stdout").read_bytes()
                # Read the installation again before this attempt is recorded, so a swap during one
                # identity's run cannot sit under a row.
                require(installation(install) == meta, f"{identity.key}: the installation changed during its run")
                # The checker's Lean guard samples the host with `ps`, which can stall under load. That
                # says nothing about the model: wait for the load and run it again, at most twice.
                if tries < 3 and code == 150 and b"TimeoutExpired: Command" in data and b"/bin/ps" in data:
                    load5 = wait_for_load()
                    continue
                break
            attempt = {"identity": identity.key, "path": RunPath.CERTIFIED_RUN.value, "command": command,
                       "exit": code, "timed_out": timed_out, "wall": round(seconds, 3), "peak_bytes": peak,
                       "guard_peak_bytes": guard_peak((output / f"{stem}.stderr").read_bytes()),
                       "load5": load5, "tries": tries, "stdout_sha256": sha256(data), "stdout": f"{stem}.stdout", "detail": ""}
            print(json.dumps(attempt, sort_keys=True), file=stream, flush=True)
            print(f"[{index}/{len(selected)}] {identity.key} exit {code} {seconds:.1f}s", flush=True)
    require(installation(install) == meta, "the installation changed during the run")


def strict_rows(out: Path) -> tuple[Any, list[Row], dict[str, dict[str, Any]]]:
    meta = json.loads((out / "manifest.json").read_text())
    inv = load(HERE / "snapshots" / f"{meta['snapshot']}.json")
    require(inv.digest() == meta["inventory_sha256"], "OUT is not a run of this inventory")
    by_key = {i.key: i for i in inv.identities}
    seen = {a["identity"]: a for a in read_attempts(out)}
    require(set(seen) <= set(by_key), "an attempt is for an identity outside the inventory")
    rows, facts = [], {}
    blank = {r.identity: r for r in unrun(inv) if r.path is RunPath.CERTIFIED_RUN}
    for identity in inv.identities:
        a = seen.get(identity.key)
        if a is None:
            rows.append(blank[identity.key])
            continue
        stdout = (out / "output" / a["stdout"]).read_bytes()
        require(sha256(stdout) == a["stdout_sha256"], f"{identity.key}: retained stdout changed")
        result = score_strict(identity.requests, identity.entry, identity.model, a["exit"], a["timed_out"], stdout,
                              STRICT_WALL, meta["strict_pins"], meta["strict_flavor"], graph=identity.graph)
        stages = (Stage("certified_run_process", a["wall"], a["peak_bytes"]),)
        rows.append(Row(inv.snapshot, inv.revision, inv.digest(), identity.key, identity.source_sha256,
                        RunPath.CERTIFIED_RUN, result.outcome, result.verdict, result.failing, result.requests,
                        stages, result.detail))
        facts[identity.key] = {"exit": a["exit"], "wall": a["wall"], "peak_bytes": a["peak_bytes"],
                               "guard_peak_bytes": a.get("guard_peak_bytes", 0), "engine_exit": result.engine_exit,
                               "entry": identity.entry}
    return inv, rows, facts


def report(out: Path, published: Path, rows_path: Path, report_path: Path) -> None:
    inv, strict, facts = strict_rows(out)
    kept = [parse(json.loads(line)) for line in (published / "rows.jsonl").read_text().splitlines() if line.strip()]
    require(not rows_path.exists() and not report_path.exists(), "an output exists")
    rust = {r.identity: r for r in kept if r.path is RunPath.RUST}
    merged = [r for r in kept if r.path is not RunPath.CERTIFIED_RUN] + strict
    aggregate(inv, merged)  # reconciles or raises
    rows_path.write_text("".join(json.dumps(r.to_json(), sort_keys=True) + "\n" for r in merged))
    table: dict[str, int] = {}
    answers: dict[str, int] = {}
    wall: dict[str, float] = {}
    for r in strict:
        table[r.outcome.value] = table.get(r.outcome.value, 0) + 1
        if r.verdict:
            answers[f"{r.outcome.value}:{r.verdict.value}"] = answers.get(f"{r.outcome.value}:{r.verdict.value}", 0) + 1
        if r.identity in facts:
            wall[r.outcome.value] = round(wall.get(r.outcome.value, 0.0) + facts[r.identity]["wall"], 1)
    gate = [r for r in strict if r.detail.startswith("readiness_rejected: ")]
    reasons: dict[str, int] = {}
    for r in gate:
        reason = r.detail.removeprefix("readiness_rejected: ")
        reasons[reason] = reasons.get(reason, 0) + 1
    scope = [r for r in gate if r.detail == "readiness_rejected: scope admission"]
    disagreements, extra = [], []
    for r in strict:
        base = rust[r.identity]
        if r.verdict is None:
            continue
        if base.verdict is None:
            extra.append({"identity": r.identity, "certified": r.verdict.value, "rust": base.outcome.value,
                          "rust_detail": base.detail[:120]})
        elif (base.verdict, base.failing_request) != (r.verdict, r.failing_request):
            disagreements.append({"identity": r.identity, "certified": [r.verdict.value, r.failing_request],
                                  "rust": [base.verdict.value, base.failing_request]})
    cost = {"identities_run": len(facts), "wall_s_total": round(sum(f["wall"] for f in facts.values()), 1),
            "wall_s_by_outcome": wall,
            "wall_s_max": max((f["wall"] for f in facts.values()), default=0),
            "wall_s_median": sorted(f["wall"] for f in facts.values())[len(facts) // 2] if facts else 0,
            "leader_peak_bytes_max": max((f["peak_bytes"] for f in facts.values()), default=0),
            "lean_guard_peak_bytes_max": max((f["guard_peak_bytes"] for f in facts.values()), default=0)}
    write(report_path, {
        "snapshot": inv.snapshot, "revision": inv.revision, "identities": len(inv.identities),
        "b3": {"outcomes": dict(sorted(table.items())), "answers": dict(sorted(answers.items()))},
        "legacy": {"status": "unavailable", "reason": LEGACY_REASON, "identities": len(inv.identities)},
        "readiness_rejected": {"identities": len(gate), "files": len({r.identity.split()[0] for r in gate}),
                               "by_reason": dict(sorted(reasons.items()))},
        "scope_admission": {"identities": len(scope), "files": len({r.identity.split()[0] for r in scope})},
        "pin_binding": ("A certified answer, and a legacy incomplete report, must name tools equal to the installation's "
                        "pins. A refusal or failure prints no tool identity, so those rows are bound only by the "
                        "runner's check of the installation before and after each identity's run."),
        "disagreements": disagreements, "certified_where_rust_has_no_answer": extra, "cost": cost})
    print(f"{inv.snapshot}: {dict(sorted(table.items()))}; disagreements {len(disagreements)}")


def sanitized(data: bytes, replacements: list[tuple[bytes, bytes]]) -> bytes:
    for old, new in replacements:
        data = data.replace(old, new)
    return data


def publish(out: Path, published: Path, dest: Path) -> None:
    """The run without host paths, rescored from the sanitized copy so the published rows match it."""
    require(not dest.exists(), f"{dest} exists")
    meta = json.loads((out / "manifest.json").read_text())
    replacements = [(os.fsencode(str(out)), b"$OUT"), (os.fsencode(meta["install"]), b"$INSTALL"),
                    (os.fsencode(str(Path.home())), b"$HOME")]
    with tempfile.TemporaryDirectory(prefix="strict-publish.") as tmp:
        stage = Path(tmp)
        (stage / "output").mkdir()
        meta["install"] = "$INSTALL"
        (stage / "manifest.json").write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n")
        lines = []
        for a in read_attempts(out):
            data = sanitized((out / "output" / a["stdout"]).read_bytes(), replacements)
            (stage / "output" / a["stdout"]).write_bytes(data)
            err = out / "output" / a["stdout"].replace(".stdout", ".stderr")
            (stage / "output" / err.name).write_bytes(sanitized(err.read_bytes(), replacements))
            a = json.loads(sanitized(json.dumps(a, sort_keys=True).encode(), replacements))
            a["stdout_sha256"] = sha256(data)
            lines.append(json.dumps(a, sort_keys=True))
        (stage / "attempts.jsonl").write_text("".join(line + "\n" for line in lines))
        dest.mkdir()
        report(stage, published, dest / "rows.jsonl", dest / "report.json")
        for name in ("manifest.json", "attempts.jsonl"):
            (dest / name).write_bytes((stage / name).read_bytes())
        # Build headers from scratch so neither layer records the publishing host.
        with (
            (dest / "output.tgz").open("wb") as raw,
            gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as compressed,
            tarfile.open(fileobj=compressed, mode="w") as archive,
        ):
            for path in sorted((stage / "output").iterdir()):
                member = tarfile.TarInfo(f"output/{path.name}")
                member.uid = member.gid = member.mtime = 0
                member.uname = member.gname = ""
                member.mode = 0o644
                member.size = path.stat().st_size
                with path.open("rb") as stream:
                    archive.addfile(member, stream)


def main(argv: list[str]) -> None:
    if argv[:1] == ["run"] and len(argv) >= 4:
        attempts(Path(argv[1]), Path(argv[2]), Path(argv[3]).resolve(), set(argv[4:]))
    elif argv[:1] == ["score"] and len(argv) == 5:
        report(Path(argv[1]), Path(argv[2]), Path(argv[3]), Path(argv[4]))
    elif argv[:1] == ["publish"] and len(argv) == 4:
        publish(Path(argv[1]).resolve(), Path(argv[2]), Path(argv[3]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (InventoryError, RowError) as error:
        sys.exit(f"strict_run: {error}")
