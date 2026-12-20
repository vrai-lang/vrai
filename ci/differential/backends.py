"""The three checkers of the F0029 differential, each read into one normalized outcome.

  rust        `spock check --json --no-cache --ignore-expect --workers 1` (the engine users run)
  production  `pipeline verdict`'s `verdictLine` over the typed translator, evaluated by stock
              Lean in one batch (formal/experimental/differential/ProductionVerdict.lean)
  f0029       `spock check --experimental-certify` from a guarded F0029 installation, contract
              checked by formal/experimental/f0029/driver_report.py

An outcome is a plain dict:

  backend   which checker
  status    safe | violation | range | fault | deadlock | empty_init      (decided)
            unsafe                         (production only: some failing state, kind unknown)
            rejected | unsupported | inconclusive | unknown | evidence_failure | error
  property  `Owner::member` of the violated invariant, for `violation`
  trace     canonical states, initial state first, where the checker reports values
  distinct, generated, depth   counts of a complete safe search, where reported
  detail    the checker's own first reason, for refusals and errors
"""
from __future__ import annotations

import functools
import hashlib
import json
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
F0029 = ROOT / "formal" / "experimental" / "f0029"
TEMPLATE = ROOT / "formal" / "experimental" / "differential" / "ProductionVerdict.lean"
sys.path.insert(0, str(F0029))
# Scratch space the guards allow: the Mac seatbelt writes only under /private/tmp.
SCRATCH = "/private/tmp" if sys.platform == "darwin" else "/tmp"


def trusted_runner(path: Path) -> bool:
    """The Mac host's delivery-v2/lane_lean.py, or this checkout's Linux guard."""
    return path.is_absolute() and (path.parts[-2:] == ("delivery-v2", "lane_lean.py")
                                   or path.parts[-3:] == ("ci", "guard", "linux_lean.py"))

DECIDED = ("safe", "violation", "range", "fault", "deadlock", "empty_init", "unsafe")
UNSAFE = ("violation", "range", "fault", "deadlock", "unsafe")
TIMEOUT = 600
RUST_TIMEOUT = 60
# Generated models stay far below this; an unbounded one stops instead of running away.
RUST_MAX_DISTINCT = "20000"


@dataclass(frozen=True)
class Tools:
    """Absolute paths. `driver` is an experimental-driver-install directory; `production` holds
    the modules production_modules.py built on top of it."""
    spock: Path
    dump: Path
    driver: Path
    production: Path
    runner: Path
    lean: Path

    @functools.cache
    def pins(self) -> str:
        proc = subprocess.run([str(self.driver / "proof-only" / "python"), "-I", "-B", "driver.py", "pins"],
                              cwd=self.driver / "proof-only", capture_output=True, text=True, check=True)
        return json.loads(proc.stdout)

    @staticmethod
    def from_dirs(driver: Path, production: Path) -> "Tools":
        tools = driver / "proof-only"
        runner = Path((tools / "runner").read_text().strip())
        version = (ROOT / "formal" / "Pipeline" / "lean-toolchain").read_text().strip().split(":")[-1]
        lean = Path.home() / f".elan/toolchains/leanprover--lean4---{version}/bin/lean"
        return Tools(spock=driver / "spock", dump=tools / "surface_ast_dump", driver=driver,
                     production=production / "modules", runner=runner, lean=lean)


def outcome(backend: str, status: str, **rest) -> dict:
    return {"backend": backend, "status": status, **rest}


def export(tools: Tools, source: Path) -> dict:
    """The exporter's source graph of one entry, as the driver and production read it."""
    proc = subprocess.run([str(tools.dump), source.name], cwd=source.parent, capture_output=True,
                          text=True, timeout=TIMEOUT)
    if proc.returncode != 0:
        raise RuntimeError(f"surface_ast_dump {source}: {proc.stderr[-400:]}")
    return json.loads(proc.stdout)


# --- rust ---------------------------------------------------------------------------------

def rust_state(value):
    """Rust prints records as objects in field order, maps as [key, value] lists, atoms and
    variants as names. Keep that shape; canonical() flattens it."""
    return value


def rust(tools: Tools, source: Path, model: str) -> dict:
    cmd = [str(tools.spock), "check", "--json", "--no-cache", "--ignore-expect", "--workers", "1",
           "--max-distinct", RUST_MAX_DISTINCT, "--model", model, source.name]
    try:
        proc = subprocess.run(cmd, cwd=source.parent, capture_output=True, text=True,
                              timeout=RUST_TIMEOUT)
    except subprocess.TimeoutExpired:
        return outcome("rust", "unknown", detail=f"over {RUST_TIMEOUT} s")
    rep = {}
    for line in proc.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get("model") == model and "outcome" in j:
            rep = j
    return read_rust(rep)


def read_rust(rep: dict) -> dict:
    if not rep:
        return outcome("rust", "error", detail="no report")
    o = rep["outcome"]
    kind = o["kind"]
    trace = [step["state"] for step in rep.get("trace", [])] or None
    counts = {k: rep.get(k) for k in ("distinct", "generated", "depth")}
    if kind == "ok":
        return outcome("rust", "safe", **counts, unchecked=rep.get("unchecked", []))
    if kind == "invariant":
        name = o.get("name", "")
        # A field's declared type, `S.f: 0..=1`, is spock's generated range invariant.
        if "::" in name:
            return outcome("rust", "violation", property=name, trace=trace)
        return outcome("rust", "range", detail=name, trace=trace)
    if kind == "deadlock":
        return outcome("rust", "deadlock", trace=trace)
    if kind == "error":
        cause = o.get("cause")
        if cause == "empty_init":
            return outcome("rust", "empty_init")
        if cause == "undefined" or (cause == "limit" and "overflow" in o.get("message", "")):
            return outcome("rust", "fault", detail=o.get("message", ""), trace=trace)
        if cause is None and not rep.get("distinct"):
            return outcome("rust", "rejected", detail=o.get("message", ""))
        return outcome("rust", "error", detail=f"{cause}: {o.get('message', '')}")
    return outcome("rust", "error", detail=f"outcome kind {kind}")


# --- production ---------------------------------------------------------------------------

def production(tools: Tools, jobs: list[tuple[str, Path, str]], work: Path,
               timeout: int = 300) -> dict[str, dict]:
    """`pipeline verdict` on every (key, graph JSON, model), one guarded Lean process each, so
    that an input whose search is slow in the interpreter costs only its own cell."""
    out = {}
    for key, graph, model in jobs:
        out[key] = production_one(tools, key, graph, model, work / key, timeout)
    return out


def production_one(tools: Tools, key: str, graph: Path, model: str, work: Path, timeout: int) -> dict:
    work.mkdir(parents=True, exist_ok=True)
    (work / "ProductionVerdict.lean").write_text(TEMPLATE.read_text())
    (work / "batch.tsv").write_text(f"{key}\t{graph}\t{model}\n")
    cmd = [sys.executable, "-B", str(tools.runner), "--lean-path", str(tools.production),
           str(tools.lean), "-j1", "-M16384", "-DwarningAsError=true", "ProductionVerdict.lean"]
    started = time.monotonic()
    try:
        proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return outcome("production", "unknown", detail=f"over {timeout} s")
    (work / "production.log").write_text(proc.stdout + proc.stderr)
    seconds = round(time.monotonic() - started, 1)
    for line in proc.stdout.splitlines():
        if line.startswith(f"DIFFERENTIAL {key} "):
            return {**read_production(json.loads(line.split(" ", 2)[2])), "seconds": seconds}
    return outcome("production", "error", detail=f"no line (lean exit {proc.returncode})")


def read_production(line: dict) -> dict:
    if "rejected" in line:
        return outcome("production", "rejected", detail=line["rejected"])
    if "decode_error" in line:
        return outcome("production", "error", detail=line["decode_error"])
    verdict = line.get("verdict")
    ignored = line.get("ignored", [])
    if verdict == "safe":
        return outcome("production", "safe", ignored=ignored,
                       **{k: line[k] for k in ("distinct", "generated", "depth")})
    if verdict == "unsafe":
        return outcome("production", "unsafe", ignored=ignored)
    if verdict == "empty_init":
        return outcome("production", "empty_init")
    if verdict == "unknown":
        return outcome("production", "unknown", detail=line.get("why", ""))
    return outcome("production", "error", detail=json.dumps(line)[:300])


# --- f0029 --------------------------------------------------------------------------------

def f0029(tools: Tools, source: Path, model: str, cache: Path | None = None) -> dict:
    """With `cache`, a raw driver answer is reused for the same installation pins, source
    bytes and model: the driver is deterministic in its verdict and costs seconds a call."""
    from driver_report import report_for  # noqa: PLC0415 (the installation's contract)
    entry = None
    if cache is not None:
        key = hashlib.sha256(json.dumps([tools.pins(), source.name, source.read_text(), model])
                             .encode()).hexdigest()
        entry = cache / f"{key}.json"
    if entry is not None and entry.is_file():
        raw = json.loads(entry.read_text())
    else:
        cmd = [str(tools.spock), "check", source.name, "--model", model, "--experimental-certify"]
        try:
            proc = subprocess.run(cmd, cwd=source.parent, capture_output=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return outcome("f0029", "unknown", detail=f"over {TIMEOUT} s")
        raw = {"exit": proc.returncode, "stdout": proc.stdout.decode(errors="replace"),
               "stderr": proc.stderr.decode(errors="replace")[-2000:]}
        if entry is not None:
            entry.parent.mkdir(parents=True, exist_ok=True)
            entry.write_text(json.dumps(raw))
    try:
        result = report_for(raw["stdout"].encode(), raw["exit"], source.name, model, "auto")
    except (ValueError, KeyError, TypeError) as e:
        return outcome("f0029", "error", detail=f"contract: {e}; exit {raw['exit']}")
    try:
        return read_f0029(result)
    except (KeyError, TypeError) as e:
        return outcome("f0029", "error", detail=f"unread report field {e}; exit {raw['exit']}")


def read_f0029(result: dict) -> dict:
    code = result["exit"]
    extra = {"strategy": result.get("strategy"), "wall_ms": result.get("wall_ms")}
    if code == 150:
        error = result.get("error") or ""
        if "the model did not load" in error:
            return outcome("f0029", "rejected", detail=error, **extra)
        return outcome("f0029", "evidence_failure", detail=error, **extra)
    report = result["evidence"]
    conclusion = report["conclusion"]
    status = conclusion["status"]
    if code == 15:
        return outcome("f0029", status, detail=conclusion.get("reason") or conclusion.get("obligation"),
                       **extra)
    artifact = (result.get("artifact") or {}).get("evidence") or {}
    if code == 0:
        states = artifact.get("closure", {}).get("states")
        counts = {"distinct": len(states)} if states is not None else {}
        return outcome("f0029", "safe", method=report["method"], **counts, **extra)
    failure = artifact["failure"]
    trace = list(reversed(failure["trace"]))
    if status == "violation":
        return outcome("f0029", "violation", property=conclusion["key"]["name"], trace=trace, **extra)
    kind = conclusion["failure"]
    if kind == "generated":
        return outcome("f0029", "range", trace=trace, **extra)
    if kind == "deadlock":
        return outcome("f0029", "deadlock", trace=trace, **extra)
    if kind == "stepFault" or (isinstance(kind, dict) and "predicateFault" in kind) or kind == "initFault":
        return outcome("f0029", "fault", detail=json.dumps(kind), trace=trace, **extra)
    return outcome("f0029", "error", detail=f"required violation {kind}", **extra)


def listed(graph: dict, model: str, key: str) -> set[str]:
    """`Owner::member` of each predicate in the model's KEY list (`invariants`, `inductive`)."""
    names = set()
    for item in graph["files"][0]["ast"]["items"]:
        body = item.get("Model")
        if body and body["name"]["text"] == model:
            for entry in body["entries"]:
                s = entry.get("Set")
                if s and s["key"]["text"] == key:
                    for e in s["value"]["kind"].get("Seq", []):
                        segs = e["kind"].get("Path", {}).get("segments", [])
                        names.add("::".join(seg["text"] for seg in segs))
    return names


def annotate(o: dict, graph: dict, model: str) -> dict:
    """Mark a Rust violation of a predicate listed only under `inductive`: spock checks those
    on every reachable state, and production's `SafeC` ignores `inductive`. A predicate that
    `invariants` also lists stays in scope, because production checks it there."""
    if (o["backend"] == "rust" and o["status"] == "violation"
            and o["property"] in listed(graph, model, "inductive") - listed(graph, model, "invariants")):
        return {**o, "inductive": True}
    return o


# --- canonical trace values ---------------------------------------------------------------

class Opaque(Exception):
    """A value whose encoding this differential does not relate across checkers."""


def atoms_of(graph: dict, model: str) -> dict[str, tuple[str, int]]:
    """Names to the driver's encoding: an atom is its declaration index within the model's
    `type X = {..}`; a payload-free variant is its index in its type's declaration."""
    names: dict[str, tuple[str, int]] = {}
    for item in graph["files"][0]["ast"]["items"]:
        t = item.get("Type")
        if t and isinstance(t["def"], dict) and "Variant" in t["def"]:
            for i, v in enumerate(t["def"]["Variant"]):
                if v.get("payload") == "None":
                    names[v["name"]["text"]] = ("v", i)
        body = item.get("Model")
        if body and body["name"]["text"] == model:
            for entry in body["entries"]:
                if "Atoms" in entry:
                    for i, atom in enumerate(entry["Atoms"]["atoms"]):
                        names[atom["text"]] = ("a", i)
    return names


def canonical_rust(value, names: dict[str, tuple[str, int]]) -> list:
    """Leaves in field order: ints, Booleans, atoms and variants by index. A map, set or
    sequence is its size, then its entries (a map entry as key then value)."""
    if isinstance(value, bool):
        return [("b", value)]
    if isinstance(value, int):
        return [("i", value)]
    if isinstance(value, str):
        if value in names:
            return [names[value]]
        raise Opaque(f"name {value}")
    if isinstance(value, dict):
        return [leaf for v in value.values() for leaf in canonical_rust(v, names)]
    if isinstance(value, list):
        return [("coll", len(value))] + [leaf for v in value for leaf in canonical_rust(v, names)]
    raise Opaque(type(value).__name__)


def canonical_f0029(value) -> list:
    if not isinstance(value, dict) or len(value) != 1:
        raise Opaque(str(value)[:80])
    (tag, body), = value.items()
    if tag == "flag":
        return [("b", body["b"])]
    if tag == "number":
        return [("i", body["i"])]
    if tag == "atom":
        return [("a", body["id"])]
    if tag in ("inl", "inr"):
        # Variant k of a payload-free type: k `inr`s then `inl`, or only `inr`s for the last.
        depth = 0
        while tag == "inr":
            depth += 1
            ((tag, body),) = body["v"].items()
        if tag == "inl":
            ((tag, body),) = body["v"].items()
        if tag != "flag" or body != {"b": False}:
            raise Opaque("variant payload")
        return [("v", depth)]
    if tag == "pair":
        return canonical_f0029(body["left"]) + canonical_f0029(body["right"])
    if tag == "map":
        entries = body["entries"]
        # Rust prints each entry as a two-element list.
        return [("coll", len(entries))] + [leaf for k, v in entries for leaf in
                                           [("coll", 2)] + canonical_f0029(k) + canonical_f0029(v)]
    if tag in ("set", "seq"):
        items = body["items"]
        return [("coll", len(items))] + [leaf for v in items for leaf in canonical_f0029(v)]
    raise Opaque(tag)


def canonical_trace(o: dict, atoms: dict[str, int]) -> list | None:
    """The trace as comparable leaves, or None where an encoding is not related."""
    trace = o.get("trace")
    if trace is None:
        return None
    try:
        if o["backend"] == "rust":
            return [canonical_rust(s, atoms) for s in trace]
        return [canonical_f0029(s) for s in trace]
    except Opaque:
        return None

