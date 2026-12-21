"""Stage negative packet checks against actual installed proof objects, then audit their logs."""
from __future__ import annotations

from collections.abc import Iterator
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
cases = runpy.run_path(str(HERE / "b0_v1_substitutions.py"))
require = cases["require"]
SOURCE = "vrai.b0-source/1"
RECORDING = "vrai.recording/1"
VERIFY = "RustSearchVerify"
SELECT = "B0V1Select"
SAME = "(kernel) let-declaration type mismatch 'same'"
LOWERING = "F0020 lowering mismatch"
Trial = tuple[str, dict, str, str]


def recording(packet: dict, nonce: str) -> Iterator[Trial]:
    short = deepcopy(packet)
    short["cover"].pop()
    short["distinct"] = 1
    yield VERIFY, short, "omitted successor", "cover not closed"
    empty = deepcopy(packet)
    empty["cover"].clear()
    empty["distinct"] = 0
    yield VERIFY, empty, "empty cover", "unsupported search or incomplete observation"
    wrong = deepcopy(packet)
    wrong["requests"][0]["key"]["occurrence"] = 1
    yield VERIFY, wrong, "changed occurrence", "declaration mismatch at request 0"
    ir = deepcopy(packet)
    program = ir["program"]
    action = program["actions"][program["model"]["next"]]
    values = action["body"]["Yield"]["kind"]["Struct"][1]
    values[0] = values[0]["kind"]["Unary"][1]
    yield VERIFY, ir, "changed successor", LOWERING
    nested = deepcopy(packet)
    program = nested["program"]
    action = program["actions"][program["model"]["next"]]
    bind = {"Bind": {"local": 0, "action": program["model"]["init"], "args": [], "then": "Stop"}}
    action["body"] = {"Any": [action["body"], bind]}
    yield SELECT, nested, "nested continuation", cases["ORDER"]
    crossed = deepcopy(packet)
    for key in ("requested", "observed", "origin"):
        if crossed[key] is not None:
            crossed[key]["run"] = nonce
    yield VERIFY, crossed, "crossed invocation", SAME


def deep(packet: dict) -> dict:
    """125 negations of self.field in a predicate cost 125 + 2 + 1 packet steps."""
    changed = deepcopy(packet)
    items = changed["graph"]["files"][0]["ast"]["items"]
    methods = next(i["Impl"]["items"] for i in items if "Impl" in i)
    body = next(f["body"] for f in methods if f["name"]["text"] == "exclusive")
    x = body["tail"]["kind"]["Unary"]["operand"]["kind"]["Binary"]["lhs"]
    require("Field" in x["kind"], "expected a field read")
    # Keep the live-site keys distinct so the grammar succeeds before the bound.
    for depth in range(125):
        span = {"lo": 1000 - depth, "hi": 1024}
        x = {"kind": {"Unary": {"op": "Not", "operand": x}}, "span": span}
    body["tail"] = x
    return changed


def mutations(group: str, proofs: Path) -> Iterator[Trial]:
    def load(model: str) -> dict:
        return json.loads((proofs / model / "rust-run.json").read_bytes())

    if group == "record":
        yield from recording(load("continuation_free"), load("b0_safe")["requested"]["run"])
        return
    if group == "source":
        yield SELECT, deep(load("b0_safe")), "packet budget 128", "B0 budget exhausted:"
    for p, label, reason in cases["cases"](proofs):
        if group == "reference":
            if reason == cases["ORDER"]:
                # Versioned preflight intercepts this first. The original recording
                # quotation separately refuses the altered action at lowering.
                reason = LOWERING
            elif reason == "B0 source receipt":
                reason = "declaration mismatch at request " + ("1" if "occurrence" in label else "0")
        yield VERIFY, p, label, reason or SAME
    bad = load("b0_bad")
    ids = bad["program"]["model"]["invariants"]
    require(ids[0] != ids[2], "expected distinct predicates")
    ids[0], ids[2] = ids[2], ids[0]
    yield VERIFY, bad, "swapped physical slots", "B0 IR inventory" if group == "source" else LOWERING


def prepared(root: Path, out: Path, mode: str) -> None:
    require(mode in {"stage", "check"}, "expected stage or check")
    stage = mode == "stage"
    if stage:
        out.mkdir(mode=0o700)
    schedule = []
    for group in ("source", "record", "reference"):
        directory = out / group
        if stage:
            directory.mkdir()
        for model in ("b0_safe", "b0_bad", "continuation_free"):
            if group == "reference" and model == "continuation_free":
                continue
            report = json.loads((root / "reports" / (model + ".json")).read_bytes())
            claim = report["claim"]
            digest = claim["input"]
            base = root / ("reference" if group == "reference" else "proofs") / digest
            packet = (base / "rust-run.json").read_bytes()
            require(sha256(packet).hexdigest() == digest == report["order"]["packet_sha256"]
                    and claim["contract"] == (RECORDING if model == "continuation_free" else SOURCE)
                    and json.loads((base / "verified.json").read_bytes())["result"] == claim["result"]
                    and (base / (VERIFY + ".olean")).is_file(), f"unverified parent {model}")
            copy = directory / model
            if stage:
                copy.mkdir()
                (copy / "rust-run.json").write_bytes(packet)
            require((copy / "rust-run.json").read_bytes() == packet, "changed parent")
        for i, (leaf, p, label, reason) in enumerate(mutations(group, directory)):
            model = p["requested"]["model"]
            claim = json.loads((root / "reports" / (model + ".json")).read_bytes())["claim"]
            parent = ("reference/" if group == "reference" else "proofs/") + claim["input"]
            profile = "legacy" if group == "reference" else "install"
            trial = f"{group}/{i}"
            path = out / trial
            schedule.append((trial, parent, profile, leaf))
            src = (root / parent / (leaf + ".lean")).read_bytes()
            data = json.dumps(p).encode()
            if stage:
                path.mkdir()
                (path / "rust-run.json").write_bytes(data)
                (path / (leaf + ".lean")).write_bytes(src)
                continue
            require((path / "rust-run.json").read_bytes() == data and
                    (path / (leaf + ".lean")).read_bytes() == src, f"changed trial {trial}")
            # The legacy gate's #eval can render a crossed nonce even when its
            # kernel check fails. That temporary rendering has no authority.
            rendering = path / "verified.json"
            if rendering.exists():
                require(group != "source" and reason == SAME and
                        json.loads(rendering.read_bytes())["run"] == p["requested"]["run"],
                        f"{trial}: unexpected temporary rendering")
            for name in ("claim.json", "route", "contract", leaf + ".olean"):
                require(not (path / name).exists(), f"{trial} unexpectedly produced {name}")
            log = (path / (leaf + ".log")).read_text().rstrip().splitlines()
            status = json.loads(log[-1])
            first = next((line.partition("error: ")[2] for line in log if "error: " in line), "")
            require(status["mode"] == "direct" and status["exit"] == 1 and status["stop_reason"] is None
                    and (first == reason or (leaf == SELECT and first.startswith(reason))),
                    f"{trial} {label}: expected {reason}, observed {first}")
            if reason == SAME:
                require("unapproved dependency in Rust search verification" in "\n".join(log),
                        f"{trial}: missing rejection of crossed proof")
            if reason == "B0 budget exhausted:":
                require(".packet" in " ".join(log) and "128 127" in " ".join(log), "wrong limit")
            print(f"{trial} rejected {label} at {reason}")
    require(len(schedule) == 29, "missing trial")
    plan = "".join(" ".join(row) + "\n" for row in schedule)
    if stage:
        (out / "trials").write_text(plan)
    else:
        require((out / "trials").read_text() == plan, "changed trials")


if __name__ == "__main__":
    prepared(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[1])
