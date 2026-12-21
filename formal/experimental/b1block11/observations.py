"""Real ordinary VM observations. No strict invocation, packet or receipt."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b1feas"))
import capture


def observe(install: Path, out: Path, key: str, source: str, name: str | None) -> None:
    model = "die_hard" if key == "die_hard" else "probe"
    entry = f"{model}.spock"
    dest = out / key
    root = dest / "root"
    root.mkdir(parents=True)
    (root / entry).write_text(source)
    export = subprocess.run([install / "surface_ast_dump", entry], cwd=root, check=True,
                            timeout=15, capture_output=True)
    listed = subprocess.run([install / "surface_ast_dump", "--inventory", entry], cwd=root,
                            check=True, timeout=15, capture_output=True)
    graph = json.loads(listed.stdout)
    (inventory,) = graph.pop("inventory")
    assert graph == json.loads(export.stdout)
    (dest / "graph.json").write_bytes(listed.stdout)
    run = subprocess.run([install / "spock", "check", entry, "--root", ".", "--model", model,
                          "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                          "--ignore-expect", "--json"], env=dict(capture.ENV, VRAI_CAPTURE=key),
                         cwd=root, timeout=15, capture_output=True, text=True)
    (dest / "vm.log").write_text(run.stderr)
    (dest / "result.json").write_text(run.stdout)
    assert run.returncode == (12 if name else 11), (key, run.stdout, run.stderr[-280:])
    events = {}
    for line in run.stderr.splitlines():
        if line.startswith("#273 "):
            _, label, raw = line.split(" ", 2)
            if label in ("input", "execution", "ir", "result"):
                assert label not in events
                events[label] = json.loads(raw)
    assert events["input"]["source"] == source
    ir, result = events["ir"], events["result"]
    assert events["execution"]["program"] == ir
    assert inventory == {
        "model": model, "invariant": [ir["fns"][j]["name"] for j in ir["model"]["invariants"]],
        "step_property": [], "temporal": [], "refinement": [], "fairness": 0,
    }
    assert result["files"] == ir["files"] == [entry]
    assert result["model"] == ir["model"]["name"] == model
    assert result["report"]["unchecked"] == []
    assert events["execution"]["run"] == result["run"] == key
    assert not result["cached"] and not result["continuation"]
    public = json.loads(run.stdout)
    assert public["unchecked"] == [] and result["report"]["distinct"] == public["distinct"]
    (variant, outcome), = result["report"]["outcome"].items()
    if name:
        assert public["outcome"] == {"kind": "invariant", "name": name}
        assert variant == "InvariantViolated" and outcome["name"] == name
    else:
        assert public["outcome"]["kind"] == "deadlock" and variant == "Deadlock"
    fields = ["big", "small"] if key == "die_hard" else ["x", "y"]
    rows = outcome["trace"]
    assert rows and len(rows) == len(public["trace"])
    for i, (row, view) in enumerate(zip(rows, public["trace"])):
        assert row["action"] == (ir["model"]["next"] if i else None) and not row["args"]
        assert [v["Int"] for v in row["fields"]] == [view["state"][k] for k in fields]
    values = [{"Struct": [ir["state"], row["fields"]]} for row in rows]
    (dest / "ir.json").write_text(json.dumps(ir))
    (dest / "rows.json").write_text(json.dumps({"rows": values}))
    (dest / "settings.json").write_text(json.dumps(result["settings"]))
    print(key, run.returncode, public["outcome"], len(rows), public["distinct"])


def main(install: Path, out: Path) -> None:
    if not __debug__:
        raise RuntimeError("observation checks require assertions")
    observe(install, out, "die_hard", capture.DIE.read_text(), "State::not_solved")
    observe(install, out, "front", (HERE / "front.spock").read_text(), "Meter::limit")
    observe(install, out, "conflict", capture.cases()["conflict"], "S::inv")
    step = "require self.x < 1; " + capture.update("1")
    observe(install, out, "simultaneous", capture.sample(step, "self.x == 0"), "S::inv")
    observe(install, out, "stuck", capture.sample(step), None)


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
