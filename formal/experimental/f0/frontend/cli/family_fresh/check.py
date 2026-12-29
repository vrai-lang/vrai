"""Exercise the experimental kernel's private atom when siblings occupy both first choices."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

CLI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CLI))
from family import anchor
from prove_cases import need
from check import digest

SPOCK = CLI.parents[4] / "spock"
BINARY = SPOCK / "target/gate/spock"
DUMP = BINARY.parent / "examples/surface_ast_dump"
MODEL = "three_rms"
LIST = "type RM = {r1, r2, r3};"
GUARD = " && self.can_commit()"
SIBLING = """
model occupied {
    type RM = {proofAtom, proofAtomX};
    init = State::init;
    next = State::next;
    deadlock = false;
}
"""


def replace_once(text: str, old: str, new: str) -> str:
    need(text.count(old) == 1, old)
    return text.replace(old, new)


def command(source: Path, verb: str, *options: str, expected: int) -> dict:
    before = source.read_bytes()
    args = [BINARY, verb, source.name, "--model", MODEL, "--local", "--json", *options]
    run = subprocess.run(args, cwd=source.parent, stdout=subprocess.PIPE, text=True)
    print(source.stem, verb, digest(source), run.returncode, run.stdout.strip())
    need(source.read_bytes() == before and run.returncode == expected, args)
    row = json.loads(run.stdout)
    need(row["model"] == MODEL, row)
    return row


def ordinary(home: Path, weak: str) -> None:
    for name, atoms, code in (("one", "r1", 0), ("two", "r1, r2", 1)):
        source = home / f"{name}.spock"
        header = f"model {MODEL} {{"
        source.write_text(replace_once(weak, header, header + f"\n    type RM = {{{atoms}}};"))
        row = command(source, "check", "--no-cache", expected=code)
        need(row["unchecked"] == [], row)
        if name == "one":
            need(row["outcome"] == {"kind": "ok"} and row["distinct"] == 4 and row["trace"] == [], row)
        else:
            need(row["outcome"] == {"kind": "invariant", "name": "State::consistent"}, row)
            trace = row["trace"]
            need(len(trace) >= 4, row)
            final = dict(trace[-1]["state"]["rm_state"])
            need(set(final) == {"r1", "r2"} and set(final.values()) == {"Aborted", "Committed"}, final)


def request_digest(source: Path) -> str:
    graph = json.loads(subprocess.check_output([DUMP, source.name], cwd=source.parent))
    need("lowered" in graph, graph)
    print(source.stem, "concrete lowering", graph["lowered"])
    need(graph["lowered"]["occupied"] is None, graph["lowered"])
    missing = graph["lowered"][MODEL]
    need(isinstance(missing, str) and missing.startswith("model three_rms needs atoms for RM:"), missing)

    # As in the CLI, send no lowering results to the family reader. Check the
    # private choice directly since even a colliding atom can be model-local.
    graph["lowered"] = {}
    extended, _ = anchor(graph, MODEL, "RM", 1, atoms=True)
    entry, = extended["files"]
    target, = [item["Model"] for item in entry["ast"]["items"]
               if item.get("Model", {}).get("name", {}).get("text") == MODEL]
    slot = target["entries"].pop()["Atoms"]
    need(slot["ty"]["text"] == "RM" and [a["text"] for a in slot["atoms"]] == ["proofAtomXX"], slot)
    need(extended == graph, "anchor changed more than the target's last entry")

    # Bind the public receipt to the entire original graph, including the sibling.
    axis = dict(name="RM", low=1, high=None, unset=True)
    request = dict(graph=graph, model=MODEL, axis=axis)
    raw = json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(raw.encode()).hexdigest()


def receipt(row: dict, expected: str, weakened: bool) -> None:
    need(row["backend"] == "kernel" and row["request"] == expected, row)
    need(row["scope"] == "every" and row["fixed"] == {}, row)
    need(row["varying"] == [dict(name="RM", kind="type", domain="1..")], row)
    need("anchor" not in row and "proofAtom" not in json.dumps(row), row)
    need(row["corpus_credit"] is False and row["experimental"] is True and row["unsigned"] is True, row)
    need(row["constraints"] == row["assumptions"] == row["omissions"] == [], row)
    need(row["requested"] == ["fault freedom", "State::consistent"], row)
    if weakened:
        need(row["status"] == "incomplete" and row["proved_scope"] is None and row["checked"] == [], row)
        need("not preserved by a step that involves 2 atoms" in row["result"]["reason"], row)
    else:
        need(row["status"] == "proved" and row["proved_scope"] == "every", row)
        need(row["checked"] == row["requested"], row)


def prove(source: Path, *, weakened: bool) -> None:
    expected = request_digest(source)
    print(source.stem, "private RM proofAtomXX, expected request", expected)
    row = command(source, "prove", "--backend", "kernel", expected=15 if weakened else 0)
    receipt(row, expected, weakened)

    # These altered receipts must still fail under -OO, without repeating a proof.
    changes = [
        dict(varying=[dict(row["varying"][0], anchor="2")]),
        dict(checked=row["requested"] if weakened else []),
        dict(proved_scope="every" if weakened else None),
        dict(corpus_credit=0),
    ]
    for change in changes:
        try:
            receipt(row | change, expected, weakened)
        except SystemExit:
            continue
        raise SystemExit(f"accepted altered {row['status']} receipt: {change}")
    print(row["status"], "rejected", len(changes), "altered receipts")


def main() -> None:
    for path in (BINARY, DUMP, SPOCK / "specs/tcommit.spock"):
        print(path.name, "sha256", digest(path))
    original = (SPOCK / "specs/tcommit.spock").read_text()
    unset = replace_once(original, LIST, "") + SIBLING
    weak = replace_once(unset, GUARD, "")
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        ordinary(home, weak)
        source = home / "family.spock"
        source.write_text(unset)
        prove(source, weakened=False)
        source.write_text(weak)
        prove(source, weakened=True)


if __name__ == "__main__":
    main()
