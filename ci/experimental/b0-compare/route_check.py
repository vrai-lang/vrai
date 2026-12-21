"""Cross-check the static B0 rule against the installed route decision (#605).

Runs on a hosted runner against an installation built from the frozen candidate.
For each identity of the shard it exports the quoted graph with the installed
exporter, then elaborates a Lean leaf that calls the candidate's own `route`
(`classify` over that graph) and records the answer. Optionally it runs the
strict CLI once per identity to separate load failures from continuation
refusals, stopping at the first terminal signal. It reads the eligibility
rows only to label, never to decide.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tarfile
import io
import time
from pathlib import Path

import eligibility

LEAF = """import B0V1Route
import SurfaceQuote
open Surface F0029.B0.V1
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
elab "gq%" : term => do F0029.quoteGraph (← IO.FS.readFile "g.json")
def g : Graph := gq%
run_cmd do
  let r := match route g {model} with
    | .ok .source => "source"
    | .ok .recording => "recording"
    | .error m => "exhausted: " ++ m
  IO.FS.writeFile "route.out" r
"""
MARK = "executable premises passed"


def lean_string(s: str) -> str:
    return json.dumps(s)


def corpus(repo: Path, snapshot: str, revision: str, cache: Path) -> Path:
    dest = cache / snapshot
    if not (dest / "spock").is_dir():
        dest.mkdir(parents=True)
        data = subprocess.check_output(["git", "archive", revision, "spock"], cwd=repo)
        with tarfile.open(fileobj=io.BytesIO(data)) as t:
            t.extractall(dest, filter="data")
    return dest


def route(install: Path, spock_dir: Path, entry: str, model: str, work: Path, timeout: int) -> dict:
    work.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    try:
        dump = subprocess.run([str(install / "surface_ast_dump"), "--inventory", entry], cwd=spock_dir,
                              capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(route="load-failure", detail="exporter timeout")
    line = dump.stdout.decode("utf-8", "replace").strip().splitlines()
    if dump.returncode or not line:
        return dict(route="load-failure", detail="exporter exit %d" % dump.returncode)
    doc = json.loads(line[0])
    if "error" in doc:
        return dict(route="load-failure", detail="parse: " + str(doc["error"])[:200])
    if model not in doc.get("models", []) and not any(model == m for m in doc.get("models", [])):
        pass  # leave the decision to the route; record that the model list did not name it
    (work / "g.json").write_bytes(line[0].encode())
    (work / "Leaf.lean").write_text(LEAF.replace("{model}", lean_string(model)))
    lean = (install / "checker/tools").read_text().strip()
    env = dict(os.environ, LEAN_PATH=f"{work}:{install}/checker/modules")
    try:
        run = subprocess.run([lean, "-j1", "-M16384", "Leaf.lean"], cwd=work, env=env, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(route="load-failure", detail="lean timeout", seconds=round(time.monotonic() - started, 2))
    out = work / "route.out"
    secs = round(time.monotonic() - started, 2)
    if run.returncode or not out.is_file():
        text = (run.stdout + run.stderr).decode("utf-8", "replace").strip()
        return dict(route="load-failure", detail="lean: " + re.sub(r"\s+", " ", text.replace(str(work), "WORK"))[:500], seconds=secs)
    text = out.read_text()
    kind = "budget-exhausted" if text.startswith("exhausted") else text
    return dict(route=kind, detail=text[:300] if kind == "budget-exhausted" else "", seconds=secs)


def cli(install: Path, spock_dir: Path, entry: str, model: str, timeout: int) -> dict:
    env = {k: v for k, v in os.environ.items() if k not in ("VRAI_CAPTURE", "LEAN_PATH", "ELAN_TOOLCHAIN")}
    started = time.monotonic()
    p = subprocess.Popen([str(install / "spock"), "check", "--experimental-certified-run",
                          "--experimental-require-certification", str(spock_dir / entry), "--model", model],
                         cwd=spock_dir, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        out, err = p.communicate(timeout=timeout)
        state = "exited"
    except subprocess.TimeoutExpired:
        p.kill()
        out, err = p.communicate()
        state = "timeout"
    text = err.decode("utf-8", "replace")
    try:
        doc = json.loads(out)
    except ValueError:
        doc = {}
    verdict = doc.get("verdict")
    error = re.sub(r"\s+", " ", str(doc.get("error") or ""))
    # The refusal text without elapsed times and byte counts.
    reason = re.sub(r"\d+(\.\d+)?(s| bytes)|\bpeak so far\b", "", error)
    reason = reason.split(" exit ")[0][-160:] if " exit " in reason else reason[:160]
    return dict(cli_state=state, cli_exit=p.returncode if state == "exited" else None,
                cli_past_continuation_gate=MARK in text or "issuing-contract" in text,
                cli_verdict=verdict, cli_reason=reason,
                cli_stderr_tail=re.sub(r"\s+", " ", " | ".join(text.strip().splitlines()[-2:]))[:240],
                cli_seconds=round(time.monotonic() - started, 1))


FIXTURES = (("b0_safe.spock", "b0_safe", "source"), ("b0_bad.spock", "b0_bad", "source"),
            ("b0_swap.spock", "three_rms", "source"), ("continuation_free.spock", "continuation_free", "recording"))


def controls(install: Path, fixtures: Path, out: Path) -> int:
    """Positive and negative controls for the harness itself, outside the corpus."""
    out.mkdir(parents=True, exist_ok=True)
    bad, lines = 0, ["| Fixture | Model | Expected route | Observed route | Detail |", "|---|---|---|---|---|"]
    for name, model, want in FIXTURES:
        got = route(install, fixtures, name, model, out / "_work" / model, 300)
        bad += got["route"] != want
        lines.append(f"| {name} | {model} | {want} | {got['route']} | {got.get('detail', '')[:120]} |")
    print("\n".join(lines))
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    if argv[-1] == "controls":
        return controls(Path(argv[0]).resolve(), Path(argv[1]).resolve(), Path(argv[2]).resolve())
    install, repo, out = Path(argv[0]).resolve(), Path(argv[1]).resolve(), Path(argv[2]).resolve()
    shard, shards = int(argv[3]), int(argv[4])
    with_cli = len(argv) > 5 and argv[5] == "--cli"
    out.mkdir(parents=True, exist_ok=True)
    cache = out / "_corpus"
    rows = []
    for name in eligibility.SNAPSHOTS:
        snap = json.loads(subprocess.check_output(["git", "show", f"origin/main:ci/baseline/snapshots/{name}.json"], cwd=repo))
        root = corpus(repo, name, snap["revision"], cache)
        for ident in snap["identities"]:
            rows.append((name, snap["revision"], root, ident))
    rows.sort(key=lambda r: (r[0], r[3]["entry"], r[3]["model"]))
    mine = rows[shard::shards]
    done = []
    with (out / f"route-{shard}.jsonl").open("w") as sink:
        for name, rev, root, ident in mine:
            entry, model = ident["entry"], ident["model"]
            src = (root / "spock" / entry).read_bytes()
            ok, clause, _ = eligibility.eligibility(entry, ident["graph"], ident["base_chain"], model, src)
            row = dict(snapshot=name, entry=entry, model=model, static_eligible=ok, static_clause=clause)
            row.update(route(install, root / "spock", entry, model, out / "_work" / f"{shard}", 300))
            if with_cli:
                row.update(cli(install, root / "spock", entry, model, 90))
            sink.write(json.dumps(row, sort_keys=True) + "\n")
            sink.flush()
            done.append(row)
    print(f"shard {shard}/{shards}: {len(done)} identities")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
