"""Controls: a step property that a step breaks has no symbolic proof.

    python3 -B edges.py BUILD OUT LEAN DUMP WRITER

- `coffee_can::thousand_beans` has 501,500 states. Its source is broken in one place. The writer must refuse
  and name the property. The kernel proves that the starts and the states still pass, and that the certificate
  of the real source for the steps is refused. It then takes the step that the writer shows, proves that it is
  a step from a state of the invariant that breaks the property, and concludes that **no** certificate passes
  the check of the steps for this hint.
- The small models of v11/controls/step_props.spock, where the Rust engine says which property fails. Those that
  hold must be proved and audited. The others must be refused at the property that the engine names.
- A proof file for another table, listing or property must not compile, and the audit must refuse a proof by states.
"""
import json
import runpy
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
prove = runpy.run_path(str(HERE / "prove.py"))
TARGET = "coffee_can::thousand_beans"
LESS = "next.bean_count() < self.bean_count()"
PARITY = "(self.white % 2 == 0) == (next.white % 2 == 0)"
# Label, text of the source, replacement, slot of the property that breaks, how it breaks.
MUTANTS = [
    ("a property that asks for two beans less", LESS, "next.bean_count() + 1 < self.bean_count()", 0, "False"),
    ("the parity of the wrong color", PARITY, PARITY.replace("white", "black"), 1, "False"),
    ("a property that faults", LESS, "10 / (next.bean_count() - self.bean_count() + 1) < 1", 0, "Fault"),
    ("a step that takes no bean out", "white: self.white - 2", "white: self.white - 1", 0, "False"),
]
SMALL = "formal/experimental/f0/frontend/v11/controls/step_props.spock"
INVARIANT = "controls/edges.spock"
# Model, place of its constraints. The engine and v11/edges.py agree that these hold.
HOLD = [("climbs", None), ("still", None), ("empty", None), ("outside_holds", 4)]
# Model, place of its constraints, the property that the engine reports, how it breaks.
BREAK = [("outside", 4, "never_four", "false"), ("shared", None, "not_from_two", "false"),
         ("falling", None, "falls", "false"), ("ordered", None, "never_four", "false"),
         ("false_first", None, "not_from_three", "false"), ("faulting", None, "faults_from_three", "faults"),
         ("fault_first", None, "faults_from_three", "faults")]


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def refused(model, source: str, asked: str, name: str, how: str) -> dict:
    """The writer must give up at this property and show a step that breaks it."""
    try:
        model.run("refused", ["graph.json", model.row["model"], source, asked, "none.json",
                              *model.row["options"].split()], None)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{model.row['model']}: the writer gave a certificate")
    found = model.diagnosis("none.json", [])
    need(found is not None and not (model.dir / "none.json").exists(), f"{model.row['model']}: no diagnosis")
    need(found["phase"] == "edges" and "step property" in found["obligation"], f"{model.row['model']}: {prove['said'](found)}")
    need(found["cti"] is not None and found["cti"]["why"] == f"a step on which {name} {how}",
         f"{model.row['model']}: {found['cti']}")
    return found


def mutant(paths: dict[str, Path], row: dict[str, str], cert: Path, names: list[str], i: int) -> str:
    label, old, new, slot, how = MUTANTS[i]
    out = paths["out"] / f"mutant{i}"
    out.mkdir()
    model = prove["Model"](row, {**paths, "out": out})
    text = (prove["ROOT"] / row["entry"]).read_text()
    need(text.count(old) == 1, f"{label}: the text to replace is not there once")
    path, asked = row["hint"].split("::")
    text = text.replace(old, new)
    model.source("graph", text)
    model.source("hint", text + (HERE / path).read_text())
    found = refused(model, "hint.json", asked, names[slot], {"False": "is false", "Fault": "faults"}[how])
    need(names[slot] in found["obligation"], f"{label}: {found['obligation']}")
    # Without the properties the writer still has a proof, so nothing else is wrong with the source.
    options = [x for x in row["options"].split() if not x.startswith("edges=")]
    model.run("states", ["graph.json", row["model"], "hint.json", asked, "states.json", *options], None)
    whole, states = json.loads(cert.read_text()), json.loads((model.dir / "states.json").read_text())
    # The shape and the cells. The hint also has the functions of the source, which differ.
    need(whole["hint"][1:3] == states["hint"][1:3], f"{label}: another hint")
    (model.dir / "cert.json").write_text(json.dumps({**whole, **states}))
    (model.dir / "cti.json").write_text(json.dumps(found["cti"]))
    model.data()
    model.module("Mutant", f"""import Data
{prove["HEADER"]}
def source : V := sym% "cti.json" "state"
def target : V := sym% "cti.json" "successor"
def cells : List Sv := sym% "cti.json" "values"

/-- Nothing else is wrong. -/
theorem starts : startCheck context hint place startFrames start pick startSubs = true := kernel_rfl%
theorem steps : stepCheck context hint step = true := kernel_rfl%
theorem properties : AroundS graph model judged := fun _ => kernel_rfl%

theorem broken : edgeCheck context hint judged.properties edges = false := kernel_rfl%

/-- The step is one of the model, from a state of the invariant, and it breaks the property. -/
theorem inside : context.lets none source = .ok true := kernel_rfl%
theorem allowed : hint.Inv (tables context.base.prog hint) source :=
  have sat := (nothing_valid (T := tables context.base.prog hint) (ρ := fun _ => .int 0)).1
  ⟨⟨_, seats_sound (σ := cells) sat kernel_rfl%, fits_sound (σ := cells) (s := .val source) sat kernel_rfl%⟩, nofun⟩
theorem taken : mem target (context.base.edges source) = true := kernel_rfl%
theorem breaks : (StepContext.mk context judged.table (some judged.setting) judged.properties).judge ⟨source, target⟩ =
    .ok (some (.stepProperty{how} {slot})) := kernel_rfl%

/-- No certificate passes. -/
theorem never (t : EdgeCert) : edgeCheck context hint judged.properties t = false := by
  cases ok : edgeCheck context hint judged.properties t
  · rfl
  · exact absurd (breaks.symm.trans (edge_sound (s := ⟨context, judged.table, some judged.setting, judged.properties⟩)
      rfl ok inside allowed target (mem_iff.mp taken))) nofun
""")
    return f"no certificate\t{prove['named'](row)}, {label}: {prove['said'](found)}"


def small(paths: dict[str, Path], name: str, constraints: int | None, breaks: tuple[str, str] | None) -> str:
    row = dict(entry=SMALL, adds="-", model=name, exclusions="-", states="-", each="8", hint=f"{INVARIANT}::template",
               constraints="-" if constraints is None else f"constraints@{constraints}", options="edges=3 pin=5")
    out = paths["out"] / f"small_{name}"
    out.mkdir()
    model = prove["Model"](row, {**paths, "out": out})
    if breaks is None:
        record = model.attempt()
        need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{name}: {record['detail']}")
        return f"proved\t{name}: {record['detail']}"
    model.graph("graph.json")
    model.graph("hint", INVARIANT, more=prove["instance"](INVARIANT, name))
    found = refused(model, "hint.json", "template", breaks[0], {"false": "is false", "faults": "faults"}[breaks[1]])
    return f"refused\t{name}: {prove['said'](found)}"


def rejected(model, name: str, label: str, text: str, message: str) -> str:
    try:
        model.module(name, text)
    except RuntimeError as e:
        need(message in (model.dir / f"{name}.log").read_text(), f"{label}: expected {message!r}, got {e}")
        return f"rejected\t{label}: {message}"
    raise SystemExit(f"{label}: it compiles")


def wrong(model) -> list[str]:
    """Proof files that must not compile, beside the proof of the target."""
    head = f"import Proof\n{prove['HEADER']}\n"
    mismatch = "(kernel) application type mismatch"
    around = "theorem bad : AroundS graph model {{ _root_.judged with {} }} := fun _ => kernel_rfl%\n"
    found = [rejected(model, f"Bad{i}", label, head + around.format(change), mismatch) for i, (label, change) in enumerate([
        ("another table for the properties", "table := context.base"),
        ("another place of the start in the table", "place := _root_.judged.place + 1"),
        ("a property left out of the listing", "setting := ⟨_root_.judged.setting.position, _root_.judged.setting.names.take 1⟩"),
        ("another place of the setting", "setting := ⟨_root_.judged.setting.position + 1, _root_.judged.setting.names⟩"),
        ("other functions as the properties", "preds := _root_.judged.preds.reverse")])]
    found.append(rejected(model, "BadNumbers", "a claim about fewer properties", head +
                          "theorem bad : numbered 0 _root_.judged.setting.names _root_.judged.preds = some (_root_.judged.properties.take 1) "
                          ":= kernel_rfl%\n", mismatch))
    found.append(rejected(model, "BadTable", "a hint that brings its own table", head +
                          "theorem bad : ({ hint with steps := ⟨[], [], []⟩ } : Hint).steps = _root_.judged.table.prog := "
                          "kernel_rfl%\n", mismatch))
    model.module("ByStates", head + f"theorem bad : {model.statement()} := (fun _ => _root_.result) @F0.V11.safeS\n")
    model.module("ByNothing", head + f"theorem bad (h : {model.statement()}) : {model.statement()} := h\n")
    for name, label, message in [("ByStates", "a proof about the steps that uses a state set", "uses the closure theorem"),
                                 ("ByNothing", "a proof about the steps that goes through nothing", "does not use")]:
        found.append(rejected(model, f"Audit{name}", label, f"import {name}\nimport SymAudit\n{prove['HEADER']}\n"
                              f'#eval auditSym `bad edgeNeeds "bad"\n', message))
    return found


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    row = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}[TARGET]
    model = prove["Model"](row, paths)
    record = model.attempt()
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{TARGET}: {record['detail']}")
    lines = [f"proved\t{TARGET}: {record['detail']}"]
    names = model.setting["names"]
    with ThreadPoolExecutor(limited(3)) as pool:
        jobs = [pool.submit(mutant, paths, row, model.dir / "cert.json", names, i) for i in range(len(MUTANTS))]
        jobs += [pool.submit(small, paths, m, c, None) for m, c in HOLD]
        jobs += [pool.submit(small, paths, m, c, (name, how)) for m, c, name, how in BREAK]
        rest = pool.submit(wrong, model)
    failed = [str(e) for job in (*jobs, rest) if (e := job.exception())]
    if failed:
        raise SystemExit("\n\n".join(failed))
    lines += [job.result() for job in jobs] + rest.result()
    (paths["out"] / "edges.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(lines), "edge controls passed")


if __name__ == "__main__":
    main()
