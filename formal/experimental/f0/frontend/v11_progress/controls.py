"""Controls: without fairness, and with a broken parity, coffee_can has no claim of progress and none that is Full.

    python3 -B controls.py BUILD OUT LEAN DUMP WRITER

Each control changes the source in one place, and the kernel checks everything against the graph of the changed source.

- The fairness is taken away, or put on an action that is not enabled where the can stutters. The proof of the states
  and of the step properties still passes, so nothing else is wrong. `CoffeeCan.lean` must then be refused, and
  `Unfair.lean` proves why: a start stutters forever, that is fair, and both properties are false of it. So no claim of
  `ProgressStatementV11` exists for the source, and no `Full` one of `TemporalStatementV11`.
- One step breaks the parity of the white beans, and still takes a bean out. The writer must refuse the step properties and
  name the parity. `Odd.lean` proves that no certificate passes there, that a fair behavior breaks the second property, and
  that the same claims do not exist.
"""
import runpy
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
run = runpy.run_path(str(HERE / "run.py"))
MODEL = "hundred_beans"
FAIR = "fairness = [weakly_fair(State::next)];"
UNFAIR = [
    ("no_fairness", "no fairness", "fairness = [];"),
    ("fair_termination", "fairness of an action that never changes the state", "fairness = [weakly_fair(State::termination)];"),
    ("fair_black", "fairness of an action that two white beans do not enable",
     "fairness = [weakly_fair(State::pick_same_color_black)];"),
]
WHITE = """            black: self.black + 1,
            white: self.white - 2,
"""
ODD = ("odd", "two white beans give one white bean", [(WHITE, "            white: self.white - 1,\n", 1)])


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def broken(model: Any, name: str) -> list[str]:
    """The file must not compile, and because of theorems of its own. Returns those that fail, in order."""
    try:
        model.own(name)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{name}.lean compiles for a source that breaks it")
    lines = (HERE / f"{name}.lean").read_text().splitlines()
    marks = [x.split(":") for x in (model.dir / f"{name}.log").read_text().splitlines()
             if x.startswith(f"{name}.lean:") and ": error" in x]
    need(bool(marks), f"{name}: no error of a theorem")
    at = sorted({int(x[1]) for x in marks})
    return list(dict.fromkeys(next(x.split()[1] for x in reversed(lines[:n]) if x.startswith("theorem ")) for n in at))


def place(paths: dict[str, Path], name: str) -> dict[str, Path]:
    return {**paths, "out": paths["out"] / name}


def unfair(paths: dict[str, Path], name: str, label: str, new: str) -> str:
    paths = place(paths, name)
    paths["out"].mkdir()
    model = run["Can"](MODEL, paths, [(FAIR, new, 3)])
    model.prove()  # every state and every step is as safe as before
    model.fair()
    model.own("Unfair")
    axioms = model.audit("Unfair", "unfair", ["F0.V11.Progress.refused", "F0.V11.Progress.withheld", "F0.V11.Fairness.Fair",
                                               "F0.V11.answers"])
    at = broken(model, "CoffeeCan")
    need("one_clause" in at, f"{label}: CoffeeCan.lean fails at {at} and not at the clause")
    return f"refused\t{label}: CoffeeCan.lean fails at {', '.join(at)}, both properties are refuted, and no claim is Full\n{axioms.strip()}"


def odd(paths: dict[str, Path]) -> str:
    name, label, changes = ODD
    paths = place(paths, name)
    paths["out"].mkdir()
    (paths["out"] / "asked").mkdir()
    asked = run["Can"](MODEL, place(paths, "asked"), changes)
    try:
        asked.hint()
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{label}: the writer gave a certificate for the step properties")
    found = asked.diagnosis("cert.json")
    need(found is not None and found["phase"] == "edges" and "loop_invariant" in found["obligation"]
         and found["cti"] is not None and found["cti"]["why"] == "a step on which loop_invariant is false",
         f"{label}: {found}")
    model = run["Can"](MODEL, paths, changes, parity=False)
    model.prove()
    model.fair()
    model.own("Odd")
    axioms = model.audit("Odd", "odd", ["F0.V11.Sym.edge_sound", "F0.V11.Progress.withheld", "F0.V11.Fairness.Fair",
                                         "F0.V11.answers"])
    return (f"refused\t{label}: {run['prove']['said'](found)}; no certificate passes, the second property is "
            f"refuted, and no claim is Full\n{axioms.strip()}")


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    run["library"](paths)
    done = [unfair(paths, *x) for x in UNFAIR] + [odd(paths)]
    print("\n".join(done))
    print(len(done), "progress controls passed")


if __name__ == "__main__":
    main()
