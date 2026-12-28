"""Controls of the automatic ranks.

    python3 -B controls.py BUILD OUT LEAN DUMP WRITER

- The policy wins `holds` of each file of controls/, with the rank that its comment names. These files were written for this,
  so that they are won is no evidence of coverage.
- Each other model there is broken in one place. The same policy must find nothing. The kernel also checks a fair behavior on
  which the property is false, and that the source has no claim of `ProgressStatementV11` at all.
- `holds` with every name of the file changed, from another path, gets the same guesses and the same rank.
- `rules.spock` has a small model for each rule of terms.py. The rule has to suggest the quantity that the model names, and the search
  has to end with it, so a rule that never fires is seen. For these the writer decides, without the kernel.
- What is no answer about a guess is not counted as one: a source that does not parse is a row of its own, a file that an earlier
  attempt left says nothing about the next, and a duty that had its measure and fails again is a fault of the writer. So is a failure
  without a word.
"""
import json
import re
import runpy
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
auto = runpy.run_path(str(HERE / "propose.py"))
import terms  # noqa: E402  propose.py says where it is
from syntax import shape  # noqa: E402
fixed = runpy.run_path(str(HERE.parent / "check_controls.py"))
Auto, Request, graph_of, need = auto["Auto"], auto["Request"], auto["graph_of"], fixed["need"]
FAMILIES = ("gap", "empty")
BROKEN = {"unfair": "enabledness", "elsewhere": "descent", "raising": "descent"}  # what is to blame
RULES = ("less", "at_most", "not_empty", "condition", "choice", "minus", "without", "union", "entry", "constant")  # of terms.py
PAIRS = ("sum", "weighted")  # one for each weight
PLACE = "formal/experimental/f0/frontend/v11_progress/auto/controls"


def attempt(paths: dict[str, Path], entry: str, model: str, name: str) -> tuple[Any, dict[str, object]]:
    run = Auto(Request(graph_of(entry, paths["dump"]), model), name, paths)
    return run, run.run_it()


def won(paths: dict[str, Path], file: str, model: str = "holds") -> str:
    label = f"{file}::{model}"
    run, record = attempt(paths, f"{PLACE}/{file}.spock", model, file)
    need(record["outcome"] == "won", f"{label}: {record}")
    found = proposed(run)
    need(found["rank"] != 0, f"{label}: the rank zero is enough")
    axioms = (run.dir / "SettledAudit.log").read_text().strip()
    return f"won\t{label} after {record['guesses']} guesses\n{axioms}"


def proposed(run: Any) -> dict[str, Any]:
    (measure,) = json.loads((run.dir / "proposal.json").read_text())["measures"]
    return measure


def guarded(paths: dict[str, Path], file: str, entry: str, model: str) -> str:
    """Ask only the source, including for queue, which also has a hand-written proposal elsewhere."""
    label = f"{file}::{model}"
    run, record = attempt(paths, entry, model, file)
    if model in ("holds", "inline"):
        need(record["outcome"] == "won", f"{label}: {record}")
        return f"won\t{label} after {record['guesses']} guesses"
    need(record["outcome"] == "open" and record["blame"] in ("enabledness", "descent"), f"{label}: {record}")
    return f"no proof\t{label}; {fixed['disproved'](run, label)}"


def broken(paths: dict[str, Path], file: str, model: str) -> str:
    label = f"{file}::{model}"
    run, record = attempt(paths, f"{PLACE}/{file}.spock", model, file)
    need(record["outcome"] == "open" and record["blame"] == BROKEN[model], f"{label}: {record}")
    # Each broken model inherits the property from holds.
    start = (HERE / f"controls/{file}.spock").read_bytes().index(b"properties = [") + len(b"properties = [")
    expected = f"properties[0] part 0 at {PLACE}/{file}.spock byte {start}"
    need(expected in record["detail"], f"{label}: expected {expected}, got {record['detail']}")
    return f"no proof\t{label}, {record['guesses']} guesses, {record['blame']}; {fixed['disproved'](run, label)}"


def renamed(paths: dict[str, Path], file: str) -> str:
    """Only the names and the place of the file differ, so the search must take the same way."""
    text = (HERE / f"controls/{file}.spock").read_text()
    code = re.sub(r"//.*", "", text)
    kept = set(re.findall(r"\b[a-z_]+(?=\s*\()", "len( is_empty( eventually( weakly_fair(")) | {
        "struct", "impl", "action", "any", "require", "self", "fn", "model", "type", "init", "next", "invariants", "properties", "fairness", "true",
        "false", "Self", "Bool", "Temporal", "Set", "Int", "for", "in"}
    code = re.sub(r"\b[A-Za-z_]\w*\b", lambda m: m[0] if m[0] in kept else f"{'Q' if m[0][0].isupper() else 'q'}{m[0][::-1].lower()}", code)
    root = paths["out"] / f"renamed_{file}"
    (root / "elsewhere").mkdir(parents=True)
    (root / "elsewhere/other.spock").write_text(code)
    done = auto["subprocess"].run([paths["dump"], "elsewhere/other.spock"], cwd=root, capture_output=True, timeout=90)
    need(done.returncode == 0, f"{file}: the renamed source does not parse: {done.stderr.decode()[:300]}")
    runs = [Auto(Request(done.stdout, "q" + "holds"[::-1]), f"renamed_{file}_a", paths),
            Auto(Request(graph_of(f"{PLACE}/{file}.spock", paths["dump"]), "holds"), f"renamed_{file}_b", paths)]
    for run in runs:
        run.hint()
    need(runs[0].guesses == runs[1].guesses and proposed(runs[0])["helper"] == proposed(runs[1])["helper"],
         f"{file}: other names, other guesses: {runs[0].guesses} and {runs[1].guesses}")
    return f"same\t{file}::holds with other names, {runs[0].guesses} guesses"


def mixed(paths: dict[str, Path]) -> str:
    """Exercise fair continuation with a strong clause, including a clause outside next."""
    entry = f"{PLACE}/mixed.spock"
    run, record = attempt(paths, entry, "mixed", "mixed")
    need(record["outcome"] == "won", f"mixed: {record}")
    audit = (run.dir / "SettledAudit.log").read_text().strip()
    run, record = attempt(paths, entry, "starvation", "mixed")
    need(record["outcome"] == "open" and record["blame"] == "descent", f"starvation: {record}")
    counterexample = fixed["disproved"](run, "starvation")
    run, record = attempt(paths, entry, "missing", "mixed")
    need(record["outcome"] == "open" and record["blame"] == "safety" and "serve1" in record["detail"],
         f"missing: {record}")
    # Force a retry on the broken action. A bad measure should fail first,
    # but even a decreasing measure cannot make tick a step of blink.
    run.measures_first = True
    budget = auto["Budget"](run.policy.search, run.policy.memory)
    first, second = run.later
    said = run.attempt(budget, [(first, auto["Guess"](None, None))])
    need(said is not None and "entry0x0" in said, f"missing: retried fairness before rejecting the measure: {said}")
    tick = auto["Guess"](auto["Syntax"]().field("left"), 1)
    said = run.attempt(budget, [(first, tick), (second, tick)])
    need(said is not None and "serve1" in said and not (run.dir / "progress.json").exists(), f"missing: lost fairness check: {said}")
    return f"won\tmixed\n{audit}\nno proof\tstarvation, {counterexample}\nno proof\tmissing, {record['detail']}"


def windows(paths: dict[str, Path]) -> str:
    """A recurring opportunity needs strong fairness, a real opening and a decisive action."""
    entry = f"{PLACE}/windows.spock"
    run, record = attempt(paths, entry, "holds", "windows")
    need(record["outcome"] == "won" and record["helper"] == "window", f"windows::holds: {record}")
    lines = ["won\twindows::holds", (run.dir / "SettledAudit.log").read_text().strip()]
    # Reuse the real proof pieces with the wrong clauses. The kernel must reject each
    # even though the proposal writer has already said yes.
    finish, opener = run.clauses()
    for i, (step, old, new) in enumerate((("Finish", finish, opener), ("Ready", opener, finish))):
        piece = (run.dir / f"{step}0x0p0.lean").read_text()
        need(old in piece, f"missing clause in {step}")
        lines.append(fixed["rejected"](run, i, f"windows::{step} with the other clause", piece.replace(old, new)))
    for model in ("weak", "stuck", "still", "bypass"):
        run, record = attempt(paths, entry, model, "windows")
        label = f"windows::{model}"
        need(record["outcome"] == "open" and record["blame"] in ("enabledness", "descent"), f"{label}: {record}")
        lines.append(f"no proof\t{label}, {fixed['disproved'](run, label)}")
    return "\n".join(lines)


def documented() -> str:
    """Each row of the table in terms.py has a model that names it."""
    text = (HERE / "controls/rules.spock").read_text().lower()
    rows = [line.strip("| ").rsplit(" | ", 1)[0] for line in terms.__doc__.splitlines() if line.startswith("| ")][1:]
    need(len(rows) > 1, "terms.py has no table of its rules")
    for row in rows:
        need(row.lower() in text, f"no model for the rule: {row}")
    return f"rules\t{len(rows)} rows of the table, each with a model"


def fires(paths: dict[str, Path], model: str) -> str:
    """The rule suggests `rank` and nothing else, or a pair is made of what two rules suggest. The search ends with `rank`."""
    run = Auto(Request(graph_of(f"{PLACE}/rules.spock", paths["dump"]), model), "rules", paths)
    owner = "".join(x.capitalize() for x in model.split("_"))
    found = terms.Terms(json.loads(run.request.graph), owner, "step")
    said = lambda e: shape(e).replace(found.key, "key")
    want = said(found.methods["rank"]["body"]["tail"])
    if model in RULES:
        need([said(t) for t in found.found.values()] == [want], f"rules::{model}: the rule suggests {len(found.found)} quantities, or another")
    run.hint()
    hint = json.loads((run.dir / "hint.json").read_text())
    entry = next(f for f in hint["files"] if f["path"] == hint["entry"])
    (used,) = entry["ast"]["items"][-1]["Impl"]["items"]
    need(proposed(run)["rank"] == f"{owner}::{used['name']['text']}" and said(used["body"]["tail"]) == want, f"rules::{model}: the search ends with another rank")
    return f"fires\trules::{model} after {run.guesses} guesses"


def reader_messages(paths: dict[str, Path]) -> str:
    """An unsupported formula, a missing progress rule and an unsupported fairness have different sites."""
    for file, model, setting, text in (
            ("fair_recovery", "fair", "properties@4[0]", "within(1)"),
            ("fair_recovery", "unfair_parking", "properties@4[0]", "possibly_fair(State::parked)"),
            ("token_ring", "six", "properties@6[0] part 0", "State::stab"),
            ("hour_clock", "live", "properties@3[0]", "fn(s: State, next: State)"),
            ("flash_with_mutex", "live", "fairness@5", "all n: Node {")):
        entry = f"spock/specs/{file}.spock"
        source = (auto["prove"]["ROOT"] / entry).read_bytes()
        if file == "token_ring":
            # Stability now reaches rank search. Keep the missing-rule case on the same
            # property occurrence, with one more temporal operator in its definition.
            _, row = attempt(paths, entry, model, "stability_ring")
            site = f"properties[0] part 0 at {entry} byte {source.index(text.encode())}"
            need(row["outcome"] == "open" and row["blame"] == "descent" and site in row["detail"], str(row))
            goal = b"eventually(always(State::unique_token))"
            source = source.replace(goal, b"always(" + goal + b")")
            entry = str(paths["out"] / "nested.spock")
            Path(entry).write_bytes(source)
        after = source.index(b"fairness =") if setting.startswith("fairness") else 0
        offset = source.index(text.encode(), after)
        _, row = attempt(paths, entry, model, f"reader_{file}")
        need(row["outcome"] == "open" and row["blame"] == "reader", f"{model}: {row}")
        need(setting in row["detail"] and f"{entry} byte {offset}" in row["detail"],
             f"{model}: expected {setting} at {entry} byte {offset}, got {row['detail']}")
    return "open\tfive reader refusals and one rank failure with their source locations"


def unread(paths: dict[str, Path]) -> str:
    """A source that does not parse, and one that is not there, are open rows. So the requests after them still run."""
    bad = paths["out"] / "bad.spock"
    bad.write_text("model {")
    for asked in (f"{bad}::holds", f"{paths['out']}/absent.spock::holds", f"{PLACE}/gap.spock"):
        record = auto["measured"](asked, paths)
        need(record["outcome"] == "open" and record["blame"] == "reader" and record["detail"] != "-", f"{asked}: {record}")
    return "open\tthree requests that cannot be read, each as a row"


def faults(paths: dict[str, Path]) -> str:
    """The search of a model with two duties, from places where an answer of the writer is easy to take for another."""
    # Replay the shared source checks under both properties before breaking the first rank.
    run, record = attempt(paths, f"{PLACE}/gap.spock", "both", "faults")
    need(record["outcome"] == "won", f"gap::both: {record}")
    first, second = run.later
    budget, syntax = auto["Budget"](run.policy.search, run.policy.memory), auto["Syntax"]()
    unknown = auto["Guess"](syntax.field("nowhere"), 0)
    (run.dir / "progress.json.failure").write_text(json.dumps(dict(phase="near0x0", obligation="of an earlier attempt")))
    said = run.attempt(budget, [(first, unknown)])
    need(said is not None and "does not compile" in said, f"a file that an earlier attempt left: {said}")
    # The rank zero does not fall, so the first duty fails although it is given as closed.
    try:
        run.first(budget, second, [(first, auto["Guess"](None, 0))], [None], range(1))
    except auto["Open"] as e:
        need(e.blame == "writer" and "fall0x0x0" in e.detail, f"a duty that had its measure: {e}")
    else:
        raise SystemExit("a duty that had its measure fails, and the search goes on")
    # Nothing has to be measured, and the writer fails without a word.
    run.later = []
    run.attempt = lambda budget, measures: ""
    try:
        run.search()
    except auto["Open"] as e:
        need(e.blame == "writer" and e.detail, f"a writer that says nothing: {e.blame}, {e}")
    else:
        raise SystemExit("the writer fails without a word, and the search takes it for an answer")
    return "fault\tgap::both: a file that was left, an earlier duty, and a writer that says nothing"


def stability(paths: dict[str, Path]) -> str:
    """The same fair cycle satisfies recurrence and violates eventual stability."""
    entry = f"{PLACE}/stable.spock"
    lines = []
    for model in ("holds", "already", "recurrent"):
        run, row = attempt(paths, entry, model, "stable")
        need(row["outcome"] == "won", f"stable::{model}: {row}")
        lines.append(f"won\tstable::{model}")
        if model == "holds":
            piece = (run.dir / "Preserve0x0p0.lean").read_text()
            lines.append(fixed["rejected"](run, 0, "cooling fails to preserve the opposite goal",
                                          piece.replace("duty0x0.goal", "(.not duty0x0.goal)")))
    for model, blame in (("cycling", "safety"), ("stalled", "enabledness")):
        run, row = attempt(paths, entry, model, "stable")
        label = f"stable::{model}"
        need(row["outcome"] == "open" and row["blame"] == blame, f"{label}: {row}")
        lines.append(f"no proof\t{label}, {fixed['disproved'](run, label)}")
    _, row = attempt(paths, f"{PLACE}/windows.spock", "stable", "windows")
    need(row["outcome"] == "won" and row["helper"] == "window", f"windows::stable: {row}")
    lines.append("won\twindows::stable")
    return "\n".join(lines)


def triggers(paths: dict[str, Path]) -> str:
    """A trigger can first hold after the start. Only an eventual response may be delayed."""
    entry = f"{PLACE}/stable.spock"
    _, row = attempt(paths, entry, "triggered", "stable")
    need(row["outcome"] == "won", f"stable::triggered: {row}")
    lines = ["won\tstable::triggered"]
    for model in ("too_soon", "reheated"):
        run, row = attempt(paths, entry, model, "stable")
        label = f"stable::{model}"
        need(row["outcome"] == "open" and row["blame"] == "safety", f"{label}: {row}")
        lines.append(f"no proof\t{label}, {fixed['disproved'](run, label)}")
    return "\n".join(lines)


def conditional(paths: dict[str, Path]) -> str:
    """Recheck the start, the step and the end of a guarded invariant independently."""
    entry = f"{PLACE}/parcel.spock"
    run, row = attempt(paths, entry, "holds", "parcel")
    need(row["outcome"] == "won", f"parcel::holds: {row}")
    said = [f"won\tparcel::holds after {row['guesses']} guesses"]
    # On the unrestricted cube some parcels were already torn at dispatch.
    goal = (run.dir / "Goal0x0p0.lean").read_text()
    need("local0x0" in goal, "missing the invariant of the qualifying starts")
    said.append(fixed["rejected"](run, 0, "the conditional guarantee need not hold globally",
                                  goal.replace("local0x0", "rule")))
    for model in ("lost", "initial", "never"):
        other, row = attempt(paths, entry, model, "parcel")
        label = f"parcel::{model}"
        need(row["outcome"] == "open" and row["blame"] in ("safety", "descent", "enabledness"), f"{label}: {row}")
        said.append(f"no proof\t{label}, {row['blame']}, {fixed['disproved'](other, label)}")
    return "\n".join(said)


def combined(paths: dict[str, Path]) -> str:
    """A single conjunction needs a guarded invariant, intermittent service and a rank inside its premise."""
    entry = f"{PLACE}/service.spock"
    run, row = attempt(paths, entry, "holds", "service")
    need(row["outcome"] == "won" and row["helper"] == "mixed" and row["region"] == "premise", f"service::holds: {row}")
    said = ["won\tservice::holds", (run.dir / "SettledAudit.log").read_text().strip()]
    for model in ("unpaid", "missed", "stalled"):
        test, row = attempt(paths, entry, model, "service")
        label = f"service::{model}"
        need(row["outcome"] == "open" and row["blame"] in ("safety", "descent", "enabledness"), f"{label}: {row}")
        said.append(f"no proof\t{label}, {fixed['disproved'](test, label)}")
    return "\n".join(said)


def main() -> None:
    check = auto["check"]
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], sys.argv[1:], strict=True)}
    check["library"](paths, [*check["GOALS"], "V11TemporalSearch"])
    for model in ("holds", "composed"):
        print(won(paths, "batch", model), flush=True)
    for file, entry, models in (
        ("batch", f"{PLACE}/batch.spock", ("refilled",)),
        ("delivery", f"{PLACE}/delivery.spock", ("holds", "stalled")),
        ("queue", f"{HERE.parent.relative_to(auto['prove']['ROOT'])}/controls/queue.spock",
         ("holds", "escaping", "blocked", "raising", "unfair")),
        ("parked", f"{PLACE}/parked.spock", ("holds", "escaping", "inline", "interrupted")),
        ("stride", f"{PLACE}/stride.spock", ("holds", "escaping")),
        ("shipment", f"{PLACE}/shipment.spock", ("holds", "stalled", "initially")),
    ):
        for model in models:
            print(guarded(paths, file, entry, model), flush=True)
    jobs = [lambda: stability(paths), lambda: triggers(paths), lambda: combined(paths), lambda: conditional(paths),
            lambda: windows(paths), lambda: mixed(paths)] + \
        [lambda f=f: won(paths, f) for f in FAMILIES] + \
        [lambda f=f: renamed(paths, f) for f in FAMILIES] + \
        [lambda f=f, b=b: broken(paths, f, b) for f in FAMILIES for b in BROKEN] + \
        [documented] + [lambda m=m: fires(paths, m) for m in RULES + PAIRS] + [lambda: unread(paths), lambda: reader_messages(paths), lambda: faults(paths)]
    with ThreadPoolExecutor(1) as pool:  # a budget counts the whole of this process
        print("\n".join(pool.map(lambda job: job(), jobs)))
    print(len(jobs), "controls of the automatic ranks passed")


if __name__ == "__main__":
    main()
