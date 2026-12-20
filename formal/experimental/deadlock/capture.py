"""Observe fresh #273 child processes. Research diagnostics only, never an issuing parent."""
from pathlib import Path
import json
import secrets
import subprocess
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
SPEC = "specs/two_phase_handshake.spock"
PROFILE = {"SPOCK_VM": "1", "SPOCK_PACK": "0", "SPOCK_FLAT": "0", "SPOCK_SROA": "0"}
SETTINGS = dict(backend="Vm", cache=False, coi=False, expected_distinct=None, gpu=False,
                max_distinct=None, max_memory_bytes=None, por=False, progress=False, workers=1)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def capture(install: Path, directory: Path, spec: str, model: str, data: bytes,
            expected: int, *, historical: bool) -> dict:
    directory.mkdir()
    source = directory / spec
    source.parent.mkdir(exist_ok=True)
    source.write_bytes(data)
    binary = install / "spock"
    token = secrets.token_hex(32)
    options = [("experimental-certified-run", ""), ("experimental-require-certification", ""),
               ("model", model), ("root", ".")]
    if historical and expected != 150:
        flags = [a for k, v in options for a in ("--" + k, v) if a]
        refusal = subprocess.run([binary, "check", spec, *flags], cwd=directory,
                                 env={}, capture_output=True, timeout=90)
        reply = json.loads(refusal.stdout)
        require(refusal.returncode == 150 and reply["engine"] is None and
                reply["error"] == "outside the explicit invariant capture slice" and
                reply["evidence"] is None, "production restriction changed")
    graph = json.loads(subprocess.check_output(
        [install / "surface_ast_dump", "--inventory", spec], cwd=directory, env={}))
    subprocess.run([binary, "check", spec, "--model", model, "--ir-json", "ir.json"],
                   cwd=directory, env={}, check=True, timeout=90)
    program = json.loads((directory / "ir.json").read_bytes())
    start = perf_counter()
    child = subprocess.run([binary, "check", spec, "--root", ".", "--model", model,
                            "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                            "--ignore-expect", "--json"], env=dict(PROFILE, VRAI_CAPTURE=token),
                           cwd=directory, capture_output=True, timeout=90)
    elapsed = perf_counter() - start
    (directory / "stderr").write_bytes(child.stderr)
    (directory / "stdout").write_bytes(child.stdout)
    require(child.returncode == expected, f"wrong exit {child.returncode}: {child.stderr[:250]}")
    events: dict[str, list] = {}
    for line in child.stderr.decode().splitlines():
        prefix, tag, value = line.split(" ", 2)
        require(prefix == "#273", "unrecognized event")
        events.setdefault(tag, []).append(json.loads(value))
    execution, = events.pop("execution")
    result, = events.pop("result")
    cover = events.pop("row", [])
    require(events == dict(input=[dict(entry=spec, model=model, root=".", source=data.decode())],
                           ir=[program], edges=[[], []]) and source.read_bytes() == data,
            "source, imports or IR differ")
    require(execution["run"] == result["run"] == token and execution["program"] == program
            and execution["check"] and result["model"] == program["model"]["name"] == model
            and graph["entry"] == spec and graph["models"] == [model] and graph["root"] == "."
            and graph["lowered"][model] is None and result["files"] == program["files"] == [spec]
            and not result["cached"] and result["settings"] == SETTINGS
            and all(execution[k] == v for k, v in SETTINGS.items() if k not in ("gpu", "cache")),
            "execution identity mismatch")
    report = result["report"]
    public = json.loads(child.stdout)
    require(public["model"] == model and public["spec"] == spec and not public["warnings"]
            and public["seen_set"] == report["search"]["seen"] == "plain"
            and not report["unchecked"] and not report["witnesses"]
            and all(public[k] == report[k] for k in ("distinct", "generated", "depth",
                                                      "distinct_by_depth", "unchecked")),
            "public result differs")
    if expected == 0:
        count = 288 if spec == "two_phase.spock" else 4
        require(public["outcome"] == {"kind": "ok"} and report["outcome"] == "Ok"
                and not public["trace"] and len(cover) == report["distinct"] == count,
                "incomplete closure")
        rows = cover
    else:
        tag, kind = ("Deadlock", "deadlock") if expected == 11 else ("Error", "error")
        trace = report["outcome"][tag]["trace"]
        require(not cover and public["outcome"]["kind"] == kind and len(trace) == 3
                and [s["state"] for s in public["trace"]] == [{"x": i} for i in range(3)]
                and [s["fields"] for s in trace] == [[{"Int": i}] for i in range(3)],
                "unexpected trace")
        if expected == 150:
            require(report["outcome"][tag]["kind"] == "Undefined" and
                    "division by zero" in public["outcome"]["message"], "wrong fault")
        rows = [{"Struct": [program["state"], s["fields"]]} for s in trace]
    print(f"{spec}/{model} exit {expected}, rows {len(rows)}, "
          f"child {elapsed * 1000:.2f} ms, engine {public['seconds'] * 1000:.3f} ms")
    return dict(graph=graph, model=model, program=program, options=options, rows=rows,
                distinct=report["distinct"], exit=child.returncode)


def run(install: Path, out: Path, *, historical: bool) -> None:
    data = (HERE / "halt.spock").read_bytes()
    fault = data.replace(b"self.x < 2", b"1 / (2 - self.x) >= 0")
    spock = HERE.parents[2] / "spock"
    safe = capture(install, out / "safe", Path(SPEC).name, "mc", (spock / SPEC).read_bytes(), 0, historical=historical)
    sets = capture(install, out / "sets", "two_phase.spock", "three_rms",
                   (spock / "specs/two_phase.spock").read_bytes(), 0, historical=historical)
    dead = capture(install, out / "dead", "halt.spock", "halt", data, 11, historical=historical)
    error = capture(install, out / "fault", "halt.spock", "halt", fault, 150, historical=historical)
    disabled = out / "disabled"
    disabled.mkdir()
    (disabled / "halt.spock").write_bytes(data.replace(b"deadlock = true", b"deadlock = false"))
    graph = json.loads(subprocess.check_output(
        [install / "surface_ast_dump", "--inventory", "halt.spock"], cwd=disabled, env={}))
    subprocess.run([install / "spock", "check", "halt.spock", "--model", "halt",
                    "--ir-json", "ir.json"], cwd=disabled, env={}, check=True)
    ir = json.loads((disabled / "ir.json").read_bytes())
    require(not ir["model"]["deadlock"] and dead["rows"] == error["rows"], "invalid controls")
    (out / "cases.json").write_text(json.dumps(dict(
        safe=safe, sets=sets, dead=dead, fault=error, wrongGraph=dict(dead, graph=graph),
        wrongIR=dict(dead, program=ir), disabled=dict(dead, graph=graph, program=ir))))
    print("observed closure 0 / deadlock 11 / step fault 150, identical witness states")


if __name__ == "__main__":
    engine_only = sys.argv[1:2] == ["--engine-only"]
    install, out = sys.argv[2:] if engine_only else sys.argv[1:]
    run(Path(install).resolve(strict=True), Path(out).resolve(strict=True),
        historical=not engine_only)
