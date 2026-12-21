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
from hashlib import sha256
from pathlib import Path

import frozen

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
    """Extract the snapshot's spock tree from git into a directory this run creates. Never reuse one."""
    dest = cache / snapshot
    if dest.exists():
        raise SystemExit(f"{dest} already exists: refusing to reuse an extraction this run did not make")
    dest.mkdir(parents=True)
    data = subprocess.check_output(["git", "archive", revision, "spock"], cwd=repo)
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        t.extractall(dest, filter="data")
    return dest


def graph_digest(spock_dir: Path, doc: dict) -> str:
    """The inventory's source digest over the bytes on disk, for the files the exporter listed (inventory.py)."""
    files = [[f["path"], sha256((spock_dir / f["path"]).read_bytes()).hexdigest()] for f in doc["files"]]
    return sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def route(install: Path, spock_dir: Path, entry: str, model: str, work: Path, timeout: int,
          pinned: str | None = None) -> dict:
    """Export and classify one identity. With `pinned`, the graph bytes must match it before Lean runs.

    The row's source_sha256 is the digest observed on disk, or None when the exporter gave no graph.
    """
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
    observed = graph_digest(spock_dir, doc)
    if pinned is not None and observed != pinned:
        return dict(route="custody-failure", detail=f"graph bytes {observed} differ from the frozen {pinned}",
                    source_sha256=observed)
    (work / "g.json").write_bytes(line[0].encode())
    (work / "Leaf.lean").write_text(LEAF.replace("{model}", lean_string(model)))
    lean = (install / "checker/tools").read_text().strip()
    env = dict(os.environ, LEAN_PATH=f"{work}:{install}/checker/modules")
    try:
        run = subprocess.run([lean, "-j1", "-M16384", "Leaf.lean"], cwd=work, env=env, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(route="load-failure", detail="lean timeout", seconds=round(time.monotonic() - started, 2),
                    source_sha256=observed)
    out = work / "route.out"
    secs = round(time.monotonic() - started, 2)
    if run.returncode or not out.is_file():
        text = (run.stdout + run.stderr).decode("utf-8", "replace").strip()
        return dict(route="load-failure", detail="lean: " + re.sub(r"\s+", " ", text.replace(str(work), "WORK"))[:500],
                    seconds=secs, source_sha256=observed)
    text = out.read_text()
    kind = "budget-exhausted" if text.startswith("exhausted") else text
    return dict(route=kind, detail=text[:300] if kind == "budget-exhausted" else "", seconds=secs, source_sha256=observed)


def refusal(error: str) -> tuple[str, str]:
    """Split a CLI error into a stable reason and the verifier's own text after ` exit N: `.

    The reason drops elapsed times and byte counts so identical refusals group. The
    detail keeps the leaf failure text (up to 4000 characters) that the reason cuts off.
    """
    error = re.sub(r"\s+", " ", error)
    reason = re.sub(r"\d+(\.\d+)?(s| bytes)|\bpeak so far\b", "", error)
    detail = error.split(" exit ", 1)[1][:4000] if " exit " in error else ""
    reason = reason.split(" exit ")[0][-160:] if " exit " in reason else reason[:160]
    return reason, detail


CERTIFIED = ("certified", "certified_violation")
LEAF_ERROR = re.compile(r"B1/B2 verifier (?:Some\(-?\d+\)|None): ([A-Za-z0-9_]+) exit -?\d+: ")
# The leaf's first Lean error is a throw of the candidate's SpockIR JSON decoders
# (SpockIR/Json.lean `unknown Type`, `unknown TypeDefKind`; SpockIR/ValueJson.lean `unsupported value`).
DECODER_ERROR = re.compile(r"[A-Za-z0-9_]+\.lean:\d+:\d+: error: (?:unknown Type|unknown TypeDefKind|unsupported value) \S")
# The one continuation refusal, verbatim from the candidate's certified_strict/order.rs (#608).
CONTINUATION_REFUSAL = "unsupported: nested action continuation (Rust and IR evaluator order, #608)"


def stage(state: str, doc: dict, stderr: str) -> tuple[str, bool | None, str | None]:
    """Where the strict CLI stopped, from its JSON report: (stage, past continuation gate, verifier leaf).

    The B1/B2 verifier runs only after the continuation eligibility gate (search.rs), and its
    failure reaches the report's error, not the outer stderr. So any verifier error is past the
    gate. It is a decoder divergence only when the leaf's Lean error is a SpockIR decoder throw;
    any other verifier error (a heartbeat timeout, say) is a verifier-failure. Only the exact
    #608 refusal is a continuation refusal. Anything else is unknown, and the gate is then known
    only if stderr shows the premises passing.
    """
    error = str(doc.get("error") or "")
    seen = True if MARK in stderr or "issuing-contract" in stderr else None
    if state != "exited":
        return "unknown", seen, None
    if doc.get("verdict") in CERTIFIED:
        return "certified", True, None
    leaf = LEAF_ERROR.match(error)
    if leaf and DECODER_ERROR.match(error[leaf.end():]):
        return "decoder-divergence", True, leaf.group(1)
    if error.startswith("B1/B2 verifier"):
        return "verifier-failure", True, leaf.group(1) if leaf else None
    if error.strip() == CONTINUATION_REFUSAL:
        return "continuation-refusal", False, None
    return "unknown", seen, None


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
    if not isinstance(doc, dict):
        doc = {}
    verdict = doc.get("verdict")
    reason, detail = refusal(str(doc.get("error") or ""))
    where, past, leaf = stage(state, doc, text)
    return dict(cli_state=state, cli_exit=p.returncode if state == "exited" else None,
                cli_stage=where, cli_past_continuation_gate=past, cli_leaf=leaf,
                cli_verdict=verdict, cli_reason=reason, cli_detail=detail,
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
    inventory, _ = frozen.load()
    roots = {}
    for ident in inventory:
        snap = (ident["snapshot"], ident["revision"])
        if snap not in roots:
            roots[snap] = corpus(repo, ident["snapshot"], ident["revision"], cache)
    rows = [(i["snapshot"], i["revision"], roots[(i["snapshot"], i["revision"])], i) for i in inventory]
    rows.sort(key=lambda r: (r[0], r[3]["entry"], r[3]["model"]))
    mine = rows[shard::shards]
    done = []
    with (out / f"route-{shard}.jsonl").open("w") as sink:
        for name, rev, root, ident in mine:
            entry, model = ident["entry"], ident["model"]
            row = dict(snapshot=name, revision=rev, entry=entry, model=model, source_sha256=None,
                       static_eligible=ident["eligible"], static_clause=ident["first_failed_clause"])
            row.update(route(install, root / "spock", entry, model, out / "_work" / f"{shard}", 300,
                             pinned=ident["source_sha256"]))
            if with_cli and row["route"] != "custody-failure":
                row.update(cli(install, root / "spock", entry, model, 90))
            sink.write(json.dumps(row, sort_keys=True) + "\n")
            sink.flush()
            done.append(row)
    print(f"shard {shard}/{shards}: {len(done)} identities")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
