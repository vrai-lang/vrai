"""One ordinary VM observation for the mixed-layout regression, using B1V1Samples."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b1feas"))
from capture import ENV


def gauge(install: Path, out: Path) -> None:
    dest = out / "captures" / "gauge"
    root = dest / "root"
    root.mkdir(parents=True)
    entry = "probe.spock"
    source = (HERE / "gauge.spock").read_text()
    (root / entry).write_text(source)
    graph = subprocess.run([install / "surface_ast_dump", entry], cwd=root,
                           check=True, timeout=15, capture_output=True)
    (dest / "graph.json").write_bytes(graph.stdout)
    run = subprocess.run([install / "spock", "check", entry, "--root", ".", "--model", "probe",
                          "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                          "--ignore-expect", "--json"], env=dict(ENV, VRAI_CAPTURE="gauge"),
                         cwd=root, timeout=15, text=True, capture_output=True)
    (dest / "vm.log").write_text(run.stderr)
    (dest / "result.json").write_text(run.stdout)
    if run.returncode != 12:
        raise ValueError(f"expected a named violation, got {run.returncode}")
    events = {}
    for line in run.stderr.splitlines():
        if line.startswith("#273 "):
            _, key, data = line.split(" ", 2)
            if key not in {"input", "execution", "ir", "result"}:
                continue
            if key in events:
                raise ValueError(f"repeated event {key}")
            events[key] = json.loads(data)
    ir, executed, result = events["ir"], events["execution"], events["result"]
    if (events["input"]["source"] != source or executed["program"] != ir or
            executed["run"] != "gauge" or result["run"] != "gauge" or
            result["cached"] or result["continuation"]):
        raise ValueError("expected one fresh execution of gauge")
    report = json.loads(run.stdout)
    outcome = result["report"]["outcome"]["InvariantViolated"]
    if (report["unchecked"] or outcome["name"] != "Gauge::below" or
            report["outcome"] != {"kind": "invariant", "name": outcome["name"]}):
        raise ValueError("wrong reported request")
    trace = outcome["trace"]
    if len(trace) != 3 or len(report["trace"]) != len(trace):
        raise ValueError("expected three chronological rows")
    for i, (row, public) in enumerate(zip(trace, report["trace"])):
        state = public["state"]
        if (row["args"] or row["action"] != (ir["model"]["next"] if i else None) or
                row["fields"] != [{"Int": state["right"]}, {"Bool": state["live"]},
                                  {"Int": state["left"]}]):
            raise ValueError(f"public and executed views disagree at {i}")
    rows = [{"Struct": [ir["state"], row["fields"]]} for row in trace]
    (dest / "ir.json").write_text(json.dumps(ir))
    (dest / "rows.json").write_text(json.dumps({"rows": rows}))
    (dest / "settings.json").write_text(json.dumps(result["settings"]))


if __name__ == "__main__":
    gauge(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
