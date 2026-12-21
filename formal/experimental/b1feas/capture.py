"""Small diagnostic roots, plus the unmodified corpus source. No issuance."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

DIE = Path(__file__).resolve().parents[3] / "spock/specs/die_hard.spock"
MIN = "fn min(m: Int, n: Int) -> Int { if m < n { m } else { n } }"
ENV = dict(SPOCK_VM="1", SPOCK_PACK="0", SPOCK_SROA="0", SPOCK_FLAT="0")


def sample(body: str = "self", inv: str = "true", helpers: str = "") -> str:
    return f"""struct S {{ x: Int, y: Int, }}
{helpers}
impl S {{
    action init() -> S {{ S {{ x: 0, y: 0 }} }}
    action next(self) -> S {{ {body} }}
    fn inv(self) -> Bool {{ {inv} }}
}}
model probe {{ init = S::init; next = S::next; invariants = [S::inv]; }}
"""


def update(expr: str) -> str:
    return f"S {{ ..self, x: {expr} }}"


def cases() -> dict[str, str]:
    same = update("self.x")
    sources = {"die_hard": DIE.read_text()}
    sources["bare"] = sample(update("0"))
    for n in (1, 2, 3, 6):
        sources[f"arms{n}"] = sample("any { " + ", ".join(update(str(i)) for i in range(n)) + " }")
    sources["arms40"] = sample("any { " + ", ".join(update(str(i % 2)) for i in range(40)) + " }")
    a, b, c = (update(str(i)) for i in range(3))
    sources["arms_left"] = sample(f"any {{ any {{ {a}, {b} }}, {c} }}")
    sources["arms_right"] = sample(f"any {{ {a}, any {{ {b}, {c} }} }}")
    cond = "if self.x == 0 { min(self.x + 1, 2) <= 1 } else { min(self.x, 2) < 1 }"
    sources["call_guard"] = sample(f"require {cond}; " + update("1"), helpers=MIN)
    sources["call_pred"] = sample(update("1"), cond, MIN)
    for name, op in (("lt", "<"), ("gt", ">"), ("le", "<="), ("ge", ">=")):
        sources[name] = sample(same, f"self.x {op} self.y")
    for name, expr in (("single", "min(self.x, 2)"), ("nested", "min(min(self.x, 2), 3)"),
                       ("later", "min(2, min(self.x, 3))")):
        sources[name] = sample(update(expr), helpers=MIN)
        sources[name + "_let"] = sample(f"let v = {expr}; " + update("v"), helpers=MIN)
    sources["chain"] = sample(update("cap(self.x)"), helpers=
                              "fn cap(x: Int) -> Int { min(x, 1) }\n" + MIN)
    sources["shadow"] = sample("let a = 1; let a = a - 1; " + update("a"))
    sources["formal"] = sample(update("f(self.x)"), helpers=
                               "fn f(a: Int) -> Int { let a = a - a; a }")
    sources["lexical"] = sample("let a = 1; let b = a; let a = 0; " + update("b"))
    sources["capture"] = sample("let m = 1; " + update("min(0, m)"), helpers=MIN)
    for name, expr in (("neg", "-1"), ("edge", "-9223372036854775807"),
                       ("minimum", "-9223372036854775808"), ("outside", "-9223372036854775809"),
                       ("maximum", "9223372036854775807"), ("positive", "9223372036854775808"),
                       ("computed", "-9223372036854775807 - 1")):
        sources[name] = sample(update(expr))
    step = "require self.x <= 0; " + update("1")
    sources["require"] = sample(step)
    sources["both"] = sample(step, "self.x == 0")
    # Depend on the live initial x. The true guard must reach checked addition.
    overflow = update("9223372036854775807 + (1 - self.x)")
    for name, guard in (("enabled", "=="), ("disabled", "!=")):
        arm = "{ require self.x " + guard + " 0; " + overflow + " }"
        sources[name] = sample("any { " + arm + ", " + same + " }")
    sources["only"] = sample("require self.x == 0; " + overflow)
    sources["mixed"] = sample("any { " + same + ", " + overflow + " }")
    sources["conflict"] = sample(overflow, "self.x != 0")
    return sources


def one(install: Path, out: Path, key: str, source: str) -> None:
    name = "die_hard" if key == "die_hard" else "probe"
    entry = f"{name}.spock"
    dest = out / key
    root = dest / "root"
    root.mkdir(parents=True)
    (root / entry).write_text(source)
    graph = subprocess.run([install / "surface_ast_dump", entry], cwd=root,
                           capture_output=True, check=True).stdout
    (dest / "graph.json").write_bytes(graph)
    run = subprocess.run([install / "spock", "check", entry, "--root", ".", "--model", name,
                          "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                          "--ignore-expect", "--json"], env=dict(ENV, VRAI_CAPTURE=key),
                         cwd=root, timeout=15, capture_output=True, text=True)
    (dest / "vm.log").write_text(run.stderr)
    (dest / "result.json").write_text(run.stdout)
    events = {}
    for line in run.stderr.splitlines():
        if line.startswith("#273 "):
            _, label, value = line.split(" ", 2)
            if label in ("input", "execution", "ir", "result"):
                assert label not in events
                events[label] = json.loads(value)
    if key in {"outside", "positive"}:
        message = "this integer doesn't fit in 64 bits"
        assert run.returncode == 150 and not ({"execution", "ir"} & events.keys())
        assert json.loads(graph)["error"] == json.loads(run.stdout)["outcome"]["message"] == message
        print(key, "rejected before execution")
        return
    if "ir" not in events:
        raise ValueError(f"{key}: {run.returncode} {run.stderr[-350:]} {run.stdout[:300]}")
    assert events["input"]["source"] == source
    assert events["execution"]["run"] == events["result"]["run"] == key
    assert events["execution"]["program"] == events["ir"]
    assert events["result"]["continuation"] is False
    (dest / "ir.json").write_text(json.dumps(events["ir"]))
    if key in {"die_hard", "both", "require", "conflict", "enabled", "mixed", "only"}:
        # Compare public and private chronological integer rows, then let
        # CertifiedRun.readRows recheck every value against the IR layout.
        public = json.loads(run.stdout)
        (variant, outcome), = events["result"]["report"]["outcome"].items()
        if key == "conflict":
            assert public["outcome"] == {"kind": "invariant", "name": "S::inv"}
            assert (variant, outcome["name"]) == ("InvariantViolated", "S::inv")
        rows = outcome["trace"]
        assert rows and len(rows) == len(public["trace"])
        fields = ["big", "small"] if key == "die_hard" else ["x", "y"]
        m = events["ir"]["model"]
        for i, (row, view) in enumerate(zip(rows, public["trace"])):
            assert row["action"] == (m["next"] if i else None) and not row["args"]
            assert [v["Int"] for v in row["fields"]] == [view["state"][k] for k in fields]
        values = [{"Struct": [events["ir"]["state"], row["fields"]]} for row in rows]
        (dest / "rows.json").write_text(json.dumps({"rows": values}))
    if key == "minimum":
        assert b'"Int":-9223372036854775808' in graph
    if key == "edge":
        assert b'"op":"Neg"' in graph and b'"Int":9223372036854775807' in graph
    if key in {"enabled", "mixed", "only"}:
        outcome = json.loads(run.stdout)["outcome"]
        assert run.returncode == 150 and outcome["cause"] == "undefined"
        assert "integer overflow" in outcome["message"]
    elif key in {"require", "call_guard"}:
        assert run.returncode == 11 and json.loads(run.stdout)["outcome"]["kind"] == "deadlock"
    elif key == "call_pred":
        assert run.returncode == 12
        assert json.loads(run.stdout)["outcome"] == {"kind": "invariant", "name": "S::inv"}
    else:
        assert run.returncode == (12 if key in {"die_hard", "lt", "gt", "both", "conflict"} else 0), key
    if key == "arms40":
        reply = json.loads(run.stdout)
        assert reply["outcome"]["kind"] == "ok"
        assert (reply["distinct"], reply["generated"]) == (2, 81)
    if key == "die_hard":
        assert run.returncode == 12
        reply = json.loads(run.stdout)
        assert (reply["distinct"], reply["generated"]) == (14, 73)
        assert reply["outcome"] == {"kind": "invariant", "name": "State::not_solved"}
        assert [(r["state"]["big"], r["state"]["small"]) for r in reply["trace"]] == [
            (0, 0), (5, 0), (2, 3), (2, 0), (0, 2), (5, 2), (4, 3)]
    print(key, run.returncode, sha256((dest / "ir.json").read_bytes()).hexdigest()[:12])


def main(install: Path, out: Path) -> None:
    if not __debug__:
        raise RuntimeError("capture requires enabled assertions")
    assert sha256(DIE.read_bytes()).hexdigest() == "6538cac8140ca5a99eb225a1aac9dc9526860570fcf912db02e4b9f5b4cbb8d7"
    for exe in ("spock", "surface_ast_dump"):
        print(exe, sha256((install / exe).read_bytes()).hexdigest())
    for key, source in cases().items():
        one(install, out, key, source)


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
