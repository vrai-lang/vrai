"""Offline #586 comparison of source selection with the actual #608 VM event."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SPECS = HERE.parents[2] / "spock/specs"
LIFE = SPECS / "voucher_life_cycle.spock"
TX = SPECS / "voucher_transaction.spock"
# #586 snapshot f43eaed74. The second entry imports the first.
PINS = {
    LIFE: "f72555f72303c4226884804223d949ffc9ed9674f6b85284eb2e85e768a182b2",
    TX: "5864555e567065a32ea527b7faf0edba88d11afb32f26ddbe84a8b6e38273c4f",
}
SELECTIONS = {
    "three_vouchers": (LIFE, 64),
    "paired": (HERE / "repeat.spock", 3),
    "transfer": (TX, 4197),
    "redeem": (TX, 4199),
    "cancel": (TX, 4199),
}


# Independent half-open byte spans in the entry unit, including the closing brace.
DECLARATIONS = {
    LIFE: {"State::consistent": [1803, 2096]},
    TX: {"State::type_ok": [6323, 6483], "State::consistent": [6489, 6728]},
    HERE / "repeat.spock": {"Dial::low": [326, 366], "Dial::high": [371, 412]},
}


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def pinned() -> None:
    for spec, digest in PINS.items():
        require(sha256(spec.read_bytes()).hexdigest() == digest, f"changed #586 source {spec.name}")


def mutations(rows: list[dict]) -> None:
    original = {row["model"]: row for row in rows}

    def attack(label: str, reason: str, model: str = "three_vouchers") -> dict:
        row = dict(deepcopy(original[model]), label=label, reject=reason)
        rows.append(row)
        return row

    def items(row: dict) -> list[dict]:
        return row["graph"]["files"][0]["ast"]["items"]

    missing = items(attack("missing spec", "missing or ambiguous spec"))
    del missing[-2]
    ambiguous = items(attack("ambiguous spec", "missing or ambiguous spec"))
    ambiguous.insert(-1, deepcopy(ambiguous[-2]))
    duplicate = items(attack("ambiguous model", "missing or ambiguous model"))
    duplicate.append(deepcopy(duplicate[-1]))
    other = items(attack("wrong target", "missing or ambiguous spec"))
    other[-1]["Model"]["entries"][1]["Spec"]["spec"]["segments"][0]["text"] = "other"
    existing = items(attack("existing wrong spec", "action declaration mismatch", "paired"))
    existing[-1]["Model"]["entries"][0]["Spec"]["spec"]["segments"][0]["text"] = "fallback"
    extra = items(attack("extra spec setting", "unsupported spec entries"))
    extra[-2]["Spec"]["entries"].append(extra[-1]["Model"]["entries"][-1])
    conflict = items(attack("inline override", "unsupported model entries"))
    conflict[-1]["Model"]["entries"].append(conflict[-2]["Spec"]["entries"][0])
    action = attack("changed next site", "action declaration mismatch")["ir"]
    action["actions"][action["model"]["next"]]["span"]["lo"] += 1
    attack("policy substitution", "policy mismatch")["ir"]["model"]["deadlock"] = True
    mismatch = "request declaration or slot mismatch"
    attack("substituted declaration", mismatch)["ir"]["fns"][0]["span"]["hi"] += 1
    attack("dropped duplicate", "inventory mismatch", "paired")["ir"]["model"]["invariants"].pop()
    attack("swapped requests", mismatch, "paired")["ir"]["model"]["invariants"] = [1, 0, 0]
    attack("sibling IR", "wrong selection", "redeem")["ir"] = original["transfer"]["ir"]
    foreign = attack("imported predicate", mismatch, "cancel")["ir"]
    foreign["model"]["invariants"][1] = next(
        i for i, fn in enumerate(foreign["fns"]) if fn["name"] == "voucher_life_cycle::State::consistent")


def stage(install: Path, out: Path) -> None:
    pinned()
    require(not (install / "checker").exists(), "use the isolated capture-only CLI")
    # Reuse the #608 tests for strict exits, engine equivalence, executed IR
    # hashes, fresh packet nonces and absence of a claim across two launches.
    order = runpy.run_path(str(HERE.parent / "f0029/rust_search_order.py"))
    order["COVERS"].update({m: count for m, (_, count) in SELECTIONS.items()})
    rows = []
    for model, (source, _) in SELECTIONS.items():
        ir = order["check"](install / "spock", source, model, 0, model == "paired")
        graph = json.loads(subprocess.check_output(
            [install / "surface_ast_dump", "--inventory", source.name], cwd=source.parent))
        rows.append(dict(label=model, model=model, graph=graph, ir=ir, named=source != TX, reject=""))
    pinned()
    mutations(rows)
    (out / "cases.json").write_text(json.dumps(rows))


def check(out: Path) -> None:
    pinned()
    data = json.loads((out / "diagnostics.json").read_bytes())
    require([r["model"] for r in data] == list(SELECTIONS), "wrong or missing diagnostics")
    for r in data:
        model = r["model"]
        source, _ = SELECTIONS[model]
        text = source.read_bytes()
        require(r["continuationFree"] == (model == "paired") and not r["policy"], model)
        if source == LIFE:
            keys, entry, offset = ["State::consistent"], 2, 0
        elif source == TX:
            keys, entry, offset = ["State::type_ok", "State::consistent"], 9, 0
        else:
            keys, entry, offset = ["Dial::low", "Dial::high", "Dial::low"], 1, 1
        actions = ("Dial::start", "Dial::tick") if model == "paired" else ("State::init", "State::next")
        require((r["init"], r["next"]) == actions, f"{model}: behavior")
        occ = r["occurrences"]
        require([q["key"] for q in occ] == keys, f"{model}: requests")
        start = text.index(f"model {model} ".encode())
        for i, q in enumerate(occ):
            require((q["entry"], q["index"], q["slot"]) == (entry, i, i + offset), model)
            expected = keys[i].encode()
            pos = text.index(expected, start)
            start = pos + len(expected)
            require(q["written"] == q["path"] == [pos, start], f"{model}: occurrence {i}")
            lo, hi = DECLARATIONS[source][keys[i]]
            require(q["declaration"] == [0, [lo, hi]]
                    and text[lo:hi].startswith(b"fn " + expected.split(b"::")[1] + b"(")
                    and text[hi - 1:hi] == b"}",
                    f"{model}: declaration {i}")
        print(f"{model}: {len(keys)} aligned, no certificate")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "stage":
        stage(Path(sys.argv[2]).resolve(strict=True), Path(sys.argv[3]))
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(Path(sys.argv[2]))
    else:
        raise SystemExit("use stage INSTALL OUT or check OUT")
