"""Controls: what is said of a certificate that cannot be made, and that it never refutes a model.

    python3 -B diagnose.py BUILD OUT LEAN DUMP WRITER

- Two safe models get a true invariant that is too weak. The writer must give a counterexample to induction.
  The kernel then runs the canonical evaluator on it and proves that the full invariant excludes the state, so
  no run of the model gets there. The model stays safe, as `prove.py` shows.
- The template of the vouchers loses one predicate at a time, or gets one that is false. The diagnosis must
  name the phase and the predicate that is lost first.
- An integer in a sequence that the writer has no value for ends it with a diagnosis, at a start and at a step. It must not ask about
  that integer for ever.
- A model that really has a violation is `open`, like every model without a proof. The diagnosis does not
  say that it is unsafe, because the state that it shows need not be reachable.
"""
import json
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
prove = runpy.run_path(str(HERE / "prove.py"))
weak = runpy.run_path(str(HERE / "weak.py"))
VOUCHER = "voucher_transaction::cancel"
FILE = "templates/two_phase_commit.spock"
STARTED = "    fn started(self) -> Bool { all h: Holder { self.h_state[h] == Start } }\n"
PREPARED = "    fn prepared(self) -> Bool { all h: Holder { self.h_state[h] == Prepared } }\n"
# Label, predicate left out, text added to the template with its name, phase, predicate that is lost.
MUTANTS = [
    ("without `heard`", "State::heard", None, "step", "State::decided"),
    ("without `decided`", "State::decided", None, "step", "State::unfinished"),
    ("without `unfinished`", "State::unfinished", None, "own", None),
    ("without `type_ok`", "State::type_ok", None, "own", None),
    ("with a predicate that a step breaks", None, ("State::started", STARTED), "step", "State::started"),
    ("with a predicate that no start has", None, ("State::prepared", PREPARED), "start", "State::prepared"),
]
# Models of controls/seat.spock, and the phase in which an integer has no value.
SEATS = [("start_below", "start"), ("start_above", "start"), ("step_above", "step"), ("step_above_bound", "step")]
SOON = 60  # seconds. The writer needs less than one for these
# The provider commits before everybody is prepared.
GUARDS = ("        require self.vtp_prepared_h == { h for h: Holder };\n",
          "        require self.vtp_prepared_c == { c for c: Counterparty };\n")


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def refused(model, source: str, name: str, names: list[str]) -> dict:
    """The writer must give up and say where."""
    options = [] if model.row["options"] == "-" else model.row["options"].split()
    try:
        model.run("diagnose", ["graph.json", model.row["model"], source, name, "none.json", *options], None)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{model.row['model']}: {name} gave a certificate")
    found = model.diagnosis("none.json", names)
    need(found is not None, f"{model.row['model']}: no diagnosis")
    need(not (model.dir / "none.json").exists(), f"{model.row['model']}: a certificate was written")
    return found


def unreachable(paths: dict[str, Path], row: dict[str, str], files: list[str], name: str) -> str:
    """The counterexample to induction for a weak hint of a safe model."""
    model = prove["Model"](row, paths)
    adds = [] if row["adds"] == "-" else [row["adds"]]
    model.graph("graph" if adds else "graph.json", *adds)
    model.graph("weak", *adds, *files)
    found = refused(model, "weak.json", name, [])
    cti = found["cti"]
    need(cti is not None, f"{name}: no counterexample to induction")
    (model.dir / "cti.json").write_text(json.dumps({"state": cti["state"], "next": [cti["successor"]] if cti["successor"] else []}))
    strong = ("graph.json", row["model"])
    if row["hint"] != "-":
        path, asked = row["hint"].split("::")
        model.graph("strong", *adds, path)
        strong = ("strong.json", asked)
    model.module("Cti", f"""import SymRead
{prove["HEADER"].replace(" SourceStatementV11", "")}
def model : Context := contextStub% "graph.json" "{row['model']}"
def strong : Context := contextStub% "{strong[0]}" "{strong[1]}"
def state : V := sym% "cti.json" "state"
def next : List V := sym% "cti.json" "next"

/-- The state steps to the successor that is shown, if there is one. Otherwise it breaks the model by itself. -/
theorem shown : (match model.base.look state, next with
    | .ok (ws, none), [w] => mem w ws
    | .ok (_, some _), [] => true
    | _, _ => false) = true := kernel_rfl%

/-- The full invariant is false of the state, or of its range. So no run of the model gets there. -/
theorem outside : strong.base.sound state = false := kernel_rfl%
""")
    return f"unreachable\t{prove['named'](row)} with only {name}: {prove['said'](found)}"


def mutant(paths: dict[str, Path], row: dict[str, str], i: int) -> str:
    label, without, extra, phase, lost = MUTANTS[i]
    out = paths["out"] / f"mutant{i}"
    out.mkdir()
    model = prove["Model"](row, {**paths, "out": out})
    text = (HERE / FILE).read_text()
    names = [x for x in prove["supplied"](FILE) if x != without]
    need(without is None or len(names) == len(prove["supplied"](FILE)) - 1, f"{label}: no such predicate")
    if extra:
        names.append(extra[0])
        text = text.rstrip().removesuffix("}") + extra[1] + "}\n"
    model.graph("graph.json")
    text += f"\nmodel mutant {{\n    ..{row['model']};\n    invariants = [{', '.join(names)}];\n}}\n"
    model.graph("hint", more=text)
    found = refused(model, "hint.json", "mutant", names)
    place = found["lost"] and found["lost"]["name"]
    need((found["phase"], place) == (phase, lost), f"{label}: {found['phase']} {place}: {found['obligation'][:200]}")
    need(phase == "start" or found["cti"] is not None, f"{label}: no counterexample to induction")
    need(phase != "start" or found["cti"] is None, f"{label}: a start is no counterexample to induction")
    return f"diagnosed\t{label}: {phase}, {place or found['obligation']}"


def seat(paths: dict[str, Path], name: str, phase: str) -> str:
    row = dict(entry=str((HERE / "controls/seat.spock").relative_to(prove["ROOT"])), adds="-", model=name, exclusions="-",
               constraints="-", states="-", hint="-", options="seq=2 ints=2", each="8")
    model = prove["Model"](row, paths)
    model.graph("graph.json")
    try:
        done = subprocess.run([paths["writer"], "graph.json", name, "graph.json", name, "none.json", *row["options"].split()],
                              cwd=model.dir, capture_output=True, text=True, timeout=SOON)
    except subprocess.TimeoutExpired:
        raise SystemExit(f"{name}: the writer does not end") from None
    found = model.diagnosis("none.json", [])
    need(done.returncode != 0 and found is not None, f"{name}: no diagnosis: {done.stdout[-200:]}{done.stderr[-200:]}")
    need((found["phase"], found["obligation"]) == (phase, "a cell leaves its domain"), f"{name}: {found['phase']}: {found['obligation']}")
    key = "init" if phase == "start" else "next"
    source = (prove["ROOT"] / row["entry"]).read_bytes()
    offset = source.index(f"{key} = ".encode(), source.index(f"model {name} ".encode()))
    setting = source[offset:source.index(b";", offset)].decode()
    expected = f"{phase} obligation, {setting} at {row['entry']} byte {offset}"
    need(expected in done.stderr, f"{name}: expected {expected}, got {done.stderr[:300]}")
    if name == "step_above_bound":
        need(found["lost"] is None and (found["cti"] or {}).get("successor") is not None, f"{name}: {found}")
        need("induction example (reachability unknown) has a successor where model invariants[1] is false" in done.stderr,
             f"{name}: missed invariant on the concrete successor: {done.stderr[:300]}")
    else:
        need("induction example" not in done.stderr, f"{name}: blamed an invariant for a domain miss")
    return f"diagnosed\t{name}: {phase}, {found['obligation']}"


def load_gap(paths: dict[str, Path]) -> str:
    """A refusal before the first state still has a construct and a source range."""
    entry = "spock/examples/generic_pipeline.spock"
    name = "calibrated_batch"
    model = prove["Model"](dict(entry=entry, model=name, exclusions="-", constraints="-", states="-"), paths)
    model.graph("graph.json")
    done = subprocess.run([paths["writer"], "graph.json", name, "graph.json", name, "none.json"],
                          cwd=model.dir, capture_output=True, text=True, timeout=SOON)
    call = b"map_seq(self.readings, fn(v) { clamp_reading(v * g, 10) })"
    start = (prove["ROOT"] / entry).read_bytes().index(call)
    expected = f"generic function at {entry} bytes {start}..{start + len(call)}"
    need(done.returncode != 0 and not (model.dir / "none.json").exists(), f"{name}: expected no certificate")
    need(expected in done.stderr, f"{name}: expected {expected}, got {done.stderr[:300]}")
    return f"open\t{expected}"


def counters(paths: dict[str, Path]) -> str:
    """Check a constant range, a variable bound and a set with a hole."""
    row = dict(entry=str((HERE / "controls/counters.spock").relative_to(prove["ROOT"])), adds="-", model="counters",
               exclusions="-", constraints="-", states="-", hint="-", options="pin=8", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"counters: {record['detail']}")
    for name in ("extra_service", "extra_issue", "missing_ticket"):
        broken = prove["Model"]({**row, "model": name}, paths)
        broken.graph("graph.json")
        found = refused(broken, "graph.json", name, [])
        need(found["phase"] == "step" and found["cti"] is not None, f"{name}: {found['obligation']}")
    return "counters\tbounds proved, excess service, excess issue and missing ticket refused"


def optional_put(paths: dict[str, Path]) -> str:
    """Write a key present in some initial tables and missing from others."""
    row = dict(entry=str((HERE / "controls/optional_put.spock").relative_to(prove["ROOT"])), adds="-",
               model="stored", exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"optional put: {record['detail']}")
    broken = prove["Model"]({**row, "model": "stale"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "stale", [])
    need(found["phase"] == "step" and found["cti"] is not None, f"stale value: {found}")
    return "optional put\tinsert and replace replayed, stale value refused"


def slot_values(paths: dict[str, Path]) -> str:
    """Check a constructor with a bounded integer payload and a fault in that same expression."""
    row = dict(entry=str((HERE / "controls/slot_values.spock").relative_to(prove["ROOT"])), adds="-", model="bounded",
               exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"bounded payload: {record['detail']}")
    broken = prove["Model"]({**row, "model": "overflow"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "overflow", [])
    need((found["phase"], found["obligation"]) == ("step", "result faults"), f"overflowing payload: {found}")
    return "slot values\tbounded payload proved, overflow refused"


def set_records(paths: dict[str, Path]) -> str:
    """A symbolic field may select a member, but it may not fill a gap in the domain."""
    row = dict(entry=str((HERE / "controls/set_records.spock").relative_to(prove["ROOT"])), adds="-", model="send",
               exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"symbolic record: {record['detail']}")
    broken = prove["Model"]({**row, "model": "invalid"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "invalid", [])
    need(found["phase"] == "step" and found["cti"] is not None, f"unexpected record: {found}")
    return "set records\tsymbolic member proved, missing key refused"


def numeric_choice(paths: dict[str, Path]) -> str:
    """A range can supply either data or a map key. Only the latter needs a listing."""
    row = dict(entry=str((HERE / "controls/numeric_choice.spock").relative_to(prove["ROOT"])), adds="-",
               exclusions="-", constraints="-", states="-", hint="-", options="span=1 drawn=1", each="8")
    broken = prove["Model"]({**row, "model": "last"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "last", [])
    need(found["phase"] == "step" and found["lost"] is not None, f"last lamp: {found}")
    for name in ("address", "setting"):
        model = prove["Model"]({**row, "model": name}, paths)
        result = model.attempt()
        need(result["outcome"] == "safe" and result["audit_roots"] == 1, f"{name}: {result['detail']}")
        run = json.loads((model.dir / "cert.json").read_text())["step"][2]
        if name == "address":
            need(run[0] == 2 and len(run[1]) == 5, "the indexed update must cover all five addresses")
        else:
            need(run[0] == 3 and run[1][0] == 7, "the setting should use one symbolic return for all five values")
    return "numeric choice\tsetting stays symbolic, all addresses checked, final broken address refused"


def range_map(paths: dict[str, Path]) -> str:
    """The first write fills a table with more keys than a single cell can list."""
    row = dict(entry=str((HERE / "controls/range_map.spock").relative_to(prove["ROOT"])), adds="-",
               model="filled", exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"range map: {record['detail']}")
    broken = prove["Model"]({**row, "model": "dropped"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "dropped", [])
    need(found["phase"] == "step" and found["cti"] is not None, f"lost key: {found}")
    return "range map\tfull table replayed, exclusion of the last key refused"


def sequence_frame(paths: dict[str, Path]) -> str:
    """Preserve the quantified predicate only across the unrelated write."""
    row = dict(entry=str((HERE / "controls/sequence_frame.spock").relative_to(prove["ROOT"])), adds="-",
               model="unchanged", exclusions="-", constraints="-", states="-", hint="-", options="seq=8", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"unchanged sequence: {record['detail']}")
    changed = prove["Model"]({**row, "model": "changed"}, paths)
    changed.graph("graph.json")
    found = refused(changed, "graph.json", "changed", [])
    need(found["phase"] == "step" and found["lost"] is not None, f"changed sequence: {found}")

    # Same function number in a different program. The weaker predicate
    # survives the write of None, but cannot establish the source assertion.
    text = (prove["ROOT"] / row["entry"]).read_text()
    out = paths["out"] / "weaker"
    out.mkdir()
    weak_model = prove["Model"](changed.row, {**paths, "out": out})
    weak_model.graph("graph.json")
    weak_model.source("weak", text.replace("None => false", "None => true"))
    found = refused(weak_model, "weak.json", "changed", [])
    need(found["phase"] == "own" and "does not follow" in found["obligation"],
         f"weaker sequence predicate: {found}")
    return "sequence frame\tunrelated write proved, invalid write and weaker predicate refused"


def split_assertion(paths: dict[str, Path]) -> str:
    """Preserve both the length condition and the quantified payload check."""
    row = dict(entry=str((HERE / "controls/split_assertion.spock").relative_to(prove["ROOT"])), adds="-",
               model="retained", exclusions="-", constraints="-", states="-", hint="-", options="seq=8", each="8")
    retained = prove["Model"](row, paths)
    record = retained.attempt()
    need(record["outcome"] == "safe", f"split assertion: {record['detail']}")
    need(not (retained.dir / "cert.json.failure").exists(), "stale failure for proved assertion")
    for name in ("cleared", "corrupted"):
        model = prove["Model"]({**row, "model": name}, paths)
        model.graph("graph.json")
        found = refused(model, "graph.json", name, [])
        need(found["phase"] == "step", f"{name}: {found}")
    return "split assertion\tboth parts preserved, empty history and absent payload refused"


def assertion_retry(paths: dict[str, Path], name: str, options: str, expected: list[str]) -> str:
    """Check which attempt used the whole declaration and where the other stopped."""
    row = dict(entry=str((HERE / "controls/assertion_retry.spock").relative_to(prove["ROOT"])), adds="-",
               model=name, exclusions="-", constraints="-", states="-", hint="-", options=options, each="8")
    model = prove["Model"](row, paths)
    record = model.attempt()
    need(record["outcome"] == "safe", f"{name}: {record['detail']}")
    markers = []
    for line in (model.dir / "hint.log").read_text().splitlines():
        if line.startswith("label ") and line.endswith(": whole declaration"):
            markers.append("whole")
        elif line.startswith(("start\t", "step\t")):
            markers.append(line.split("\t", 1)[0])
    need(markers == expected, f"{name}: expected {expected}, got {markers}")
    need(not (model.dir / "cert.json.failure").exists(), f"{name}: stale failure after retry")
    return f"{name}\tsecond attempt proved, no stale failure"


def switches(paths: dict[str, Path]) -> str:
    """Independent map entries must still give the right whole state in every branch."""
    row = dict(entry=str((HERE / "controls/switches.spock").relative_to(prove["ROOT"])), adds="-", model="switches",
               exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"switches: {record['detail']}")
    missed = prove["Model"]({**row, "model": "missed"}, paths)
    missed.graph("graph.json")
    found = refused(missed, "graph.json", "missed", [])
    need(found["phase"] == "step" and found["cti"] is not None, f"missed: {found}")
    return "switches\tall entries replayed, missed change refused"


def channels(paths: dict[str, Path]) -> str:
    """Opening one channel should cost at most one step piece per choice, even with nested acknowledgements."""
    row = dict(entry=str((HERE / "controls/channels.spock").relative_to(prove["ROOT"])), adds="-", model="channels",
               exclusions="-", constraints="-", states="-", hint="-", options="piece=600", each="8")
    model = prove["Model"](row, paths)
    record = model.attempt()
    need(record["outcome"] == "safe", f"channels: {record['detail']}")
    cert = json.loads((model.dir / "cert.json").read_text())
    parts = sum(len(group) for _, (_, group) in cert["stepParts"])
    need(parts <= 3, f"opening one of three channels needs {parts} step pieces")
    broken = prove["Model"]({**row, "model": "broken"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "broken", [])
    need(found["phase"] == "step", f"broken channel: {found['obligation']}")
    return f"channels\t{parts} step pieces, broken update refused"


def initial_prefix(paths: dict[str, Path]) -> str:
    """The endpoints suggest keys. Every intermediate table still has to fit."""
    row = dict(entry=str((HERE / "controls/initial_prefix.spock").relative_to(prove["ROOT"])), adds="-",
               model="initial_prefix", exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"initial_prefix: {record['detail']}")
    for name in ("middle_longer", "middle_missing_base"):
        middle = prove["Model"]({**row, "model": name}, paths)
        middle.graph("graph.json")
        found = refused(middle, "graph.json", name, [])
        need(found["phase"] == "start" and "does not fit" in found["obligation"], f"{name}: {found}")
    return "initial_prefix\tall lengths replayed, extra and missing keys refused"


def recursive_binding(paths: dict[str, Path]) -> str:
    """The failed predicate must survive even when another action loops on the induction input."""
    entry = str((HERE / "controls/recursive_binding.spock").relative_to(prove["ROOT"]))
    for name in ("cycle", "finite"):
        model = prove["Model"](dict(entry=entry, model=name, options="-", exclusions="-", constraints="-",
                                    states="-"), paths)
        model.graph("graph.json")
        found = refused(model, "graph.json", name, [])
        need(found["phase"] == "step" and found["lost"] is not None, f"{name}: {found}")
        need((found["cti"] is None) == (name == "cycle"), f"{name}: {found}")
    return "recursive binding\tstep refused twice, concrete witness only for the terminating step"


def toggle(paths: dict[str, Path]) -> str:
    """Both values must have a successor. A disabled return cannot witness progress."""
    row = dict(entry=str((HERE / "controls/toggle.spock").relative_to(prove["ROOT"])), adds="-", model="toggle",
               exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"toggle: {record['detail']}")
    stuck = prove["Model"]({**row, "model": "stuck"}, paths)
    stuck.graph("graph.json")
    found = refused(stuck, "graph.json", "stuck", [])
    need((found["phase"], found["obligation"]) == ("own", "a deadlock"), f"stuck: {found}")
    return "toggle\tboth cases replayed, disabled successor refused"


def unsafe(paths: dict[str, Path], row: dict[str, str]) -> str:
    """The same model without the guards of its commit, which does break `consistent`."""
    out = paths["out"] / "unsafe"
    out.mkdir()
    model = prove["Model"](row, {**paths, "out": out})
    root = out / "root"
    place = root / row["entry"]
    place.parent.mkdir(parents=True)
    for other in (prove["ROOT"] / row["entry"]).parent.glob("*.spock"):
        (place.parent / other.name).write_bytes(other.read_bytes())
    text = place.read_text()
    for guard in GUARDS:
        need(text.count(guard) == 1, "the guard of the commit is not there once")
        text = text.replace(guard, "")
    place.write_text(text)
    # The mutated file has no pin, so it takes the place of the corpus for this model only.
    scope = model.graph.__func__.__globals__
    before = scope["ROOT"], scope["PINS"]
    scope["ROOT"], scope["PINS"] = root, {}
    try:
        record = model.attempt()
    finally:
        scope["ROOT"], scope["PINS"] = before
    found = model.diagnosis()
    need(record["outcome"] == "open" and record["audit_roots"] == 0, f"unsafe model: {record['outcome']}")
    need(found is not None and found["cti"] is not None and found["refutes_model"] is False, "unsafe model: no diagnosis")
    return f"open\t{row['model']} with a commit that waits for nobody: {record['detail']}"


def variant_state(paths: dict[str, Path]) -> str:
    """The last constructor payload is reached on the second step."""
    row = dict(entry=str((HERE / "controls/variant_state.spock").relative_to(prove["ROOT"])), adds="-",
               model="variants", exclusions="-", constraints="-", states="-", hint="-", options="-", each="8")
    record = prove["Model"](row, paths).attempt()
    need(record["outcome"] == "safe", f"variants: {record['detail']}")
    broken = prove["Model"]({**row, "model": "last_pair"}, paths)
    broken.graph("graph.json")
    found = refused(broken, "graph.json", "last_pair", [])
    need(found["phase"] == "step" and found["cti"] is not None, f"last pair: {found}")
    return "variants\tall constructors replayed, exclusion of the last pair refused"


def state_field(paths: dict[str, Path]) -> str:
    """A small cap stops at the field. The default reaches a recursive transition during diagnosis."""
    entry = "spock/specs/btree.spock"
    model = prove["Model"](dict(entry=entry, model="mc", exclusions="-", constraints="-", states="-"), paths)
    model.graph("graph.json")
    writer = [paths["writer"], "graph.json", "mc", "graph.json", "mc"]
    options = ["seq=8", "ints=8", "pin=8", "marks=64", "piece=600"]
    done = subprocess.run([*writer, "none.json", "cap=16", *options],
                          cwd=model.dir, capture_output=True, text=True, timeout=SOON)
    offset = (prove["ROOT"] / entry).read_bytes().index(b"args: Args")
    expected = f"no skeleton for s.args, field State.args at {entry} byte {offset}"
    need(done.returncode != 0 and not (model.dir / "none.json").exists(), "btree: expected no certificate")
    need(expected in done.stderr, f"btree: expected {expected}, got {done.stderr[:300]}")
    done = subprocess.run([*writer, "cert.json", *options], cwd=model.dir, capture_output=True, text=True,
                          timeout=prove["SECONDS"])
    need(done.returncode == 1 and not (model.dir / "cert.json").exists(),
         f"btree: expected a clean refusal, got {done.returncode}: {done.stderr[-300:]}")
    found = model.diagnosis(names=[])
    need(found is not None and found["phase"] == "step" and found["lost"] is not None, f"btree: {found}")
    return f"open\t{expected}\nbtree\tdefault cap retained the failed step"


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    rows = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}
    lines = [unreachable(paths, rows[name], files, hint) for name, files, hint in weak["WEAK"]]
    with ThreadPoolExecutor(limited(4)) as pool:
        lines += pool.map(lambda i: mutant(paths, rows[VOUCHER], i), range(len(MUTANTS)))
    lines += [seat(paths, name, phase) for name, phase in SEATS]
    lines.append(load_gap(paths))
    lines.append(counters(paths))
    lines.append(optional_put(paths))
    lines.append(slot_values(paths))
    lines.append(set_records(paths))
    lines.append(numeric_choice(paths))
    lines.append(range_map(paths))
    lines.append(sequence_frame(paths))
    lines.append(split_assertion(paths))
    lines.append(assertion_retry(paths, "retry_whole", "log=1", ["start", "step", "whole", "start", "step"]))
    # Bound the step search so only the split proof fits. Allow the state check
    # to enumerate the queue when reassembling the source declaration.
    lines.append(assertion_retry(paths, "retry_split", "log=1 seq=4 limit=200 own=1000",
                                 ["whole", "start", "start", "step"]))
    lines.append(switches(paths))
    lines.append(channels(paths))
    lines.append(initial_prefix(paths))
    lines.append(recursive_binding(paths))
    lines.append(toggle(paths))
    lines.append(variant_state(paths))
    lines.append(state_field(paths))
    lines.append(unsafe(paths, rows[VOUCHER]))
    print("\n".join(lines))
    print(len(lines), "diagnoses as expected")


if __name__ == "__main__":
    main()
