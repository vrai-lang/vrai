"""Contrast a second-step range violation at the anchor with family proof refusal."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

CLI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CLI))
from check import digest
from prove_cases import need

BINARY = CLI.parents[4] / "spock/target/gate/spock"
DUMP = BINARY.parent / "examples/surface_ast_dump"
PAIR = CLI / "ranged_pair.spock"
RANGE_ERROR = "a returned state is outside the declared control cases"


def replace_once(text: str, old: str, new: str) -> str:
    need(text.count(old) == 1, old)
    return text.replace(old, new)


def with_slot(text: str) -> str:
    text = replace_once(text, "type Item;", "type Item;\ntype Phase = 2..=3;")
    text = replace_once(text, "phase: 2..=3,", "phase: Phase, slot: (Item, Phase),")
    text = replace_once(text, "phase: 2 }", "phase: 2, slot: (right, 3) }")
    return replace_once(text, "phase: 5", "slot: (self.left, self.phase), phase: 5")


def command(source: Path, verb: str, *flags: str, expected: int) -> dict:
    before = source.read_bytes()
    args = [BINARY, verb, source.name, "--model", "pair", "--local", "--json", *flags]
    run = subprocess.run(args, cwd=source.parent, stdout=subprocess.PIPE, text=True)
    print(source.name, verb, digest(source), run.returncode, run.stdout.strip())
    need(source.read_bytes() == before and run.returncode == expected, args)
    row = json.loads(run.stdout)
    need(row["model"] == "pair", row)
    return row


def ordinary(source: Path, *, escape: bool, slot: bool) -> None:
    row = command(source, "check", "--no-cache", expected=1 if escape else 0)
    need(row["unchecked"] == [], row)
    trace = row["trace"]
    if not escape:
        # Four ordered pairs, each at both phases. The slot also returns on step two.
        need(row["outcome"] == {"kind": "ok"} and row["distinct"] == 8 and trace == [], row)
        return

    need(row["outcome"] == {"kind": "invariant", "name": "State.phase: 2..=3"}, row)
    states = [step["state"] for step in trace]
    need([state["phase"] for state in states] == [2, 3, 4], trace)
    need([step["action"] for step in trace[1:]] == ["State::next"] * 2, trace)
    left, right = states[0]["left"], states[0]["right"]
    need({left, right} <= {"a", "b"}, trace)
    if slot:
        need(states[0]["slot"] == [right, 3], trace)
    for old, new in zip(states, states[1:]):
        need((new["left"], new["right"]) == (old["right"], old["left"]), trace)
        if slot:
            need(new["slot"] == [old["left"], old["phase"]], trace)


def request_digest(source: Path) -> str:
    graph = json.loads(subprocess.check_output([DUMP, source.name], cwd=source.parent))
    need(graph.get("lowered") == {"pair": None}, graph.get("error", graph.get("lowered")))
    graph["lowered"] = {}
    axis = dict(name="Item", low=1, high=None, unset=False)
    request = dict(graph=graph, model="pair", axis=axis)
    raw = json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(raw.encode()).hexdigest()


def receipt(row: dict, request: str, escape: bool) -> None:
    need(row["backend"] == "kernel" and row["model"] == "pair" and row["request"] == request, row)
    need(row["experimental"] is True and row["unsigned"] is True and row["corpus_credit"] is False, row)
    need(row["scope"] == "every" and row["fixed"] == {}, row)
    need(row["varying"] == [dict(name="Item", kind="type", domain="1..", anchor="2")], row)
    need(row["constraints"] == row["assumptions"] == row["omissions"] == [], row)
    need(row["requested"] == ["fault freedom", "deadlock freedom"], row)
    result = row["result"]
    if escape:
        need(row["status"] == "incomplete" and row["method"] == "none", row)
        need(row["proved_scope"] is None and row["checked"] == [], row)
        # A syntax rejection or an ordinary witness cannot stand in for this refusal.
        need(set(result) == {"reason"} and isinstance(result["reason"], str), row)
        symbolic = result["reason"].split(", cutoff-enumeration:", 1)[0]
        need(symbolic.startswith("symbolic-preservation:") and RANGE_ERROR in symbolic, row)
    else:
        need(row["status"] == "proved" and row["proved_scope"] == "every", row)
        need(row["method"] == "symbolic-preservation" and row["checked"] == row["requested"], row)
        need(result["witness"] is None and result["detail"].startswith(row["method"]), row)


def prove(source: Path, *, escape: bool) -> None:
    request = request_digest(source)
    row = command(source, "prove", "--backend", "kernel", "--vary", "Item", expected=15 if escape else 0)
    receipt(row, request, escape)
    changes = [
        dict(scope="instance"),
        dict(proved_scope="instance"),
        dict(checked=["fault freedom"]),
    ]
    if escape:
        changes.extend([
            dict(status="refuted"),
            dict(result={"reason": "symbolic-preservation: unsupported syntax"}),
            dict(result=row["result"] | {"witness": {"trace": [2, 3, 4]}}),
        ])
    for change in changes:
        try:
            receipt(row | change, request, escape)
        except SystemExit:
            print(source.name, "rejected", change)
            continue
        raise SystemExit(f"accepted altered receipt: {change}")


def main() -> None:
    for path in (BINARY, DUMP, PAIR):
        print(path.name, "sha256", digest(path))
    original = PAIR.read_text()
    with tempfile.TemporaryDirectory() as tmp:
        for name, good in (("plain", original), ("tuple", with_slot(original))):
            bad = replace_once(good, "5 - self.phase", "self.phase + 1")
            for escape, text in ((False, good), (True, bad)):
                source = Path(tmp) / f"{name}_{'escape' if escape else 'swap'}.spock"
                source.write_text(text)
                ordinary(source, escape=escape, slot=name == "tuple")
                prove(source, escape=escape)


if __name__ == "__main__":
    main()
