"""Ask the audit whether proofs are general, and break its rules.

    python3 -B general.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

BUILD holds a library made by build.py. OUT must not exist yet. A proof that goes through the states in some
disguise is as true as any other, so the kernel accepts it, and only `auditGeneral` tells it from an induction by a
relation. Every case below is proved from its source to a claim, and the audit reads the root.

- The models of `controls/window.spock`, by the relation that the writer finds and by the disguises of
  `controls/Window.lean`. Each disguise must get no credit, for the reason that is named here.
- For each rule a proof that only this rule holds back: without the rule the audit must call it general. The rule is
  taken out of a copy of `SymGeneral.lean`.
- The same model under other names, whose report must be the same.

With names, it proves these models of targets.tsv instead and prints what the audit says of each. That is a report,
and no verdict is expected.
"""
import json
import os
import re
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NamedTuple

import slots

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
SOURCE = HERE / "controls/window.spock"
MARKS = ("marks", "padded", "promised", "joined", "fueled", "gated", "bolted")  # the structs with two marks that move
MORE = dict(marks="none", padded="free", promised="bounded", joined="joined", fueled="fuel", gated="gate",
            bolted="bolts")
SIZES = dict(small=3, wide=6)

FIXED = "a branch fixes every cell that the claim depends on"
FEW = "a branch leaves no more than 16 states of the cells that it depends on"
ONE = "a branch leaves only one of the cells that it depends on"
COUNTED = "a branch takes a number one value at a time"
LISTED = "a list of combined values"
LOOKUP = "a lookup in a constant table"
POINT = "several numbers are compared with constants in one condition"
PACKED = "a number that is a code for several parts"
CHOSEN = "a quantifier over a chosen list of numbers"
WAYS = dict(nested=COUNTED, points=LISTED, excluded=POINT, table=LOOKUP, bits=PACKED, codes=CHOSEN)


class Case(NamedTuple):
    """A certificate in the terms of the Data module of its model."""
    model: str
    name: str
    verdict: str
    reason: str = ""
    hint: str = "hint"
    frames: str = "startFrames"
    start: str = "start"
    subs: str = "startSubs"
    step: str = "step"
    rule: str = ""  # the rule without which the audit calls it general


def disguise(struct: str, size: str, way: str, reason: str, rule: str = "") -> Case:
    ways, most = f'"{way}" "{MORE[struct]}"', SIZES[size]
    return Case(f"{struct}_{size}", way, "enumerated", reason, f"(Window.hint {ways} {most})", "[]",
                f"(Window.start {ways})", "[]", f"(Window.step {ways} {most})", rule)


def resting(way: str, reason: str, rule: str = "") -> Case:
    return Case("resting", way, "enumerated", reason, f'(Window.restHint "{way}" 3)', "[]",
                f'(Window.restStart "{way}" 3)', "[]", f'(Window.restStep "{way}")', rule)


def lights(model: str, reason: str, rule: str = "") -> Case:
    counted = "false" if model == "lights" else "true"
    # The promise is the only invariant, or the first one.
    hint = f"(Window.lightsHint {counted} (context.base.invariants.headD 0))"
    return Case(model, "nested", "enumerated", reason, hint, "[]", f"(Window.lightsStart {counted})", "[]",
                f"(Window.lightsNested {counted} {2 if model == 'lamps' else 1})", rule)


# What the writer finds.
FOUND = [*(Case(f"{struct}_{size}", "relation", "general") for struct in MARKS for size in SIZES),
         Case("marks_huge", "relation", "general"), Case("resting", "relation", "general"),
         Case("dimmed_wide", "relation", "general"),
         Case("started", "relation", "enumerated", "4 starts are tried one by one"),
         # These proofs are by a relation too, and the rules cost them the credit. In `lights` two flags are the whole
         # state. In `filled` the guards of one step fix it. `dimmed_small` has the proof of `dimmed_wide`, but with
         # ten counts, so what is left of the state in a branch is as little as in a disguise.
         Case("lights", "relation", "enumerated", FIXED), Case("filled", "relation", "enumerated", FIXED, rule="whole"),
         Case("dimmed_small", "relation", "enumerated", FEW, rule="few"),
         # The writer looks at both lights here as well, and the audit cannot tell that from `nested`.
         Case("signs", "relation", "enumerated", ONE, rule="one")]
MADE = [
    *(disguise(struct, size, way, reason) for struct in MARKS for size in SIZES for way, reason in WAYS.items()
      if way == "nested" or size == "small"),
    *(resting(way, reason) for way, reason in WAYS.items() if way not in ("nested", "points", "table", "excluded")),
    resting("strange", "an expression that is on no reviewed rule", "expressions"),
    resting("points", LISTED, "lists"), resting("table", LOOKUP, "tables"), resting("excluded", POINT, "points"),
    disguise("bolted", "small", "nested", COUNTED, "numbers")._replace(name="numbers"),
    lights("lights", FIXED), lights("lamps", FEW), lights("signs", ONE, "one"),
    Case("resting", "skeleton", "enumerated", "has a list of combined values as its domain", "(Window.listHint 3)", "[]",
         "(Window.listStart 3)", "[]", "(Window.listStep 3)"),
    Case("marks_small", "asked", "enumerated", "a question that nothing below it needs", step="(Window.asked step)",
         rule="idle"),
    Case("resting", "pinned", "enumerated", "Move.pin", step="(Window.pinned step)"),
]
# The text of each rule in SymGeneral.lean, and what stands there without it.
RULES = {
    # Both checks of this form: what the list has, and what is looked up in it.
    "lists": [("""          unless rectangular vs do bad "a list of combined values"
        r.against env n a s""", """          let _ := vs
        let _ := s""")],
    "tables": [("| .hasKey, _, _ => bad \"a lookup in a constant table\"", "| .hasKey, _, _ => pure ()")],
    "points": [("(numbers (T tb) room (bare room) d).length ≥ 2 then",
                "(numbers (T tb) room (bare room) d).length ≥ 2 && false then")],
    "expressions": [("| .unused => bad \"an expression that is on no reviewed rule\"", "| .unused => pure ()")],
    "numbers": [("(if single.any (isCount root) then", "(if false then")],
    "whole": [("if whole.length ≥ 2 && whole.all fun", "if false && whole.all fun")],
    "few": [("(if slice.length ≥ 2 && !single.isEmpty &&", "(if false && !single.isEmpty &&")],
    "one": [("(if slice.length ≥ 3 && single.length + 1", "(if false && single.length + 1")],
    "idle": [("    | _ => note \"a question that nothing below it needs\"", "    | _ => pure ()")],
}
RENAMED = {"Marks": "Beads", "State": "Beads", "lo": "tail", "hi": "nose", "ordered": "sorted", "open": "stretch",
           "close": "shrink", "marks_small": "another", "MAX": "TOP"}


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


class Audits:
    """The library with one rule less for each of RULES, and what runs Lean on top of either."""

    def __init__(self, paths: dict[str, Path]) -> None:
        self.paths = paths

    def lean(self, cwd: Path, name: str, text: str, *first: Path) -> str:
        (cwd / f"{name}.lean").write_text(text)
        path = ":".join(map(str, (*first, cwd, self.paths["out"], self.paths["build"] / "lib")))
        with slots.LEAN:
            done = subprocess.run([self.paths["lean"], "-j1", f"-M{slots.MEMORY}", "-s262144", "-DwarningAsError=true",
                                   "-o", f"{name}.olean", f"{name}.lean"], cwd=cwd, text=True, timeout=1800,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=dict(os.environ, LEAN_PATH=path))
        (cwd / f"{name}.log").write_text(done.stdout)
        need(done.returncode == 0, f"{cwd.name}/{name} must compile:\n{done.stdout[:3000]}")
        return done.stdout

    def without(self, rule: str) -> Path:
        """A library in front of the real one, without this rule."""
        cwd = self.paths["out"] / f"without_{rule}"
        cwd.mkdir()
        text = (HERE / "SymGeneral.lean").read_text()
        for old, new in RULES[rule]:
            need(text.count(old) == 1, f"{rule}: the text of the rule is there {text.count(old)} times")
            text = text.replace(old, new)
        self.lean(cwd, "SymGeneral", text)
        return cwd

    def report(self, model: Any, name: str, imports: str, root: str, *first: Path, needs: str = "") -> dict[str, Any]:
        needs = needs or ('([``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ ' + model.needs() + ")")
        said = self.lean(model.dir, name, f"import {imports}\nimport SymGeneral\n{prove['HEADER']}\n"
                         f"#eval auditGeneral `{root} {needs} \"{name}\"\n", *first)
        found = re.findall(r"GENERALITY (\{.*\})", said)
        need(len(found) == 1, f"{model.dir.name}/{name}: {said[:2000]}")
        return json.loads(found[0])


def row(model: str, entry: str) -> dict[str, str]:
    return dict(entry=entry, adds="-", model=model, exclusions="-", constraints="-", states="-", hint="-", options="-",
                each="8")


def proved(paths: dict[str, Path], one: dict[str, str]) -> Any:
    """The proof that the writer finds, up to its audit."""
    model = prove["Model"](one, paths)
    record = model.attempt()
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{prove['named'](one)}: {record['detail']}")
    return model


def made(audits: Audits, model: Any, case: Case) -> str:
    """Prove the claim of this model by another certificate. Returns the name of the module."""
    name = f"By{case.name.capitalize()}"
    audits.lean(model.dir, name, f"""import Loaded
import Window
{prove["HEADER"]}
theorem starts : startCheck context {case.hint} place {case.frames} {case.start} pick {case.subs} = true := kernel_rfl%
theorem steps : stepCheck context {case.hint} {case.step} = true := kernel_rfl%
theorem result : {model.statement()} :=
  claim (coverage := scope) kernel_rfl% (Sym.safe {case.hint} around same_scope starts steps)
""")
    return name


def judged(audits: Audits, model: Any, case: Case, libraries: dict[str, Path]) -> str:
    module = "Proof" if case.name == "relation" else made(audits, model, case)
    found = audits.report(model, f"{module}General", module, "result")
    label = f"{case.model} {case.name}"
    need(found["verdict"] == case.verdict and any(case.reason in x for x in found["reasons"] or [""]), f"{label}: {found}")
    need(found["credit"] == (case.verdict == "general"), f"{label}: {found}")
    line = f"{found['verdict']}\t{label}: {found['leaves']} leaves" + (f", {case.reason}" if case.reason else "")
    if case.rule:
        found = audits.report(model, f"{module}Without", module, "result", libraries[case.rule])
        need(found["verdict"] == "general", f"{label} without the rule {case.rule}: {found}")
        line += f"\ngeneral\t{label}, without the rule {case.rule!r}"
    return line


def roots(audits: Audits, model: Any) -> list[str]:
    """Roots that say the same by another way than `Sym.safe`."""
    says, head = model.statement(), f"import Proof\nimport Window\n{prove['HEADER']}\n"
    lie = (f"@[implemented_by hint] def shown : Hint := Window.hint \"nested\" \"none\" 3\n"
           "theorem shown_starts : startCheck context shown place [] (Window.start \"nested\" \"none\") pick [] = true :=\n"
           "  kernel_rfl%\n"
           "theorem shown_steps : stepCheck context shown (Window.step \"nested\" \"none\" 3) = true := kernel_rfl%\n"
           f"theorem bad : {says} := claim (coverage := scope) kernel_rfl% "
           "(Sym.safe shown around same_scope shown_starts shown_steps)\n")
    cases = [
        ("ByName", "another name for the root", f"theorem bad : {says} := _root_.result\n", "general", ""),
        ("ByStates", "a duty that is proved by a list of states",
         f"theorem bad : {says} := (fun _ => _root_.result) @F0.V11.closedC\n", "mixed", "uses F0.V11.closedC"),
        ("ByOther", "a claim that is taken for granted", f"theorem bad (h : {says}) : {says} := h\n", "unclassified",
         "does not use"),
        ("ByPair", "a proof in another form", f"theorem bad : {says} := (And.intro _root_.result trivial).1\n",
         "unclassified", "the proof"),
        ("ByCode", "a hint whose code is another one", lie, "unclassified", "is not its definition")]
    found = []
    for name, label, text, verdict, reason in cases:
        audits.lean(model.dir, name, head + text)
        said = audits.report(model, f"{name}General", name, "bad")
        need(said["verdict"] == verdict and any(reason in x for x in said["reasons"] or [""]), f"{label}: {said}")
        found.append(f"{verdict}\t{label}" + (f": {reason}" if reason else ""))
    said = audits.report(model, "FiniteGeneral", "Proof\nimport V11ConstrainCert", "F0.V11.safeC")
    need(said["verdict"] == "finite", f"a proof by a list of states: {said}")
    return [*found, "finite\ta proof by a list of states"]


def others(paths: dict[str, Path]) -> list[str]:
    """Proofs of progress and of a ranking. They pass their own audits, and get no credit here. The writers of their
    certificates are found below a proof, although no list has them."""
    check, rank = (runpy.run_path(str(HERE.parent / x)) for x in ("v11_progress/check.py", "v11_rank/rank.py"))
    paths = {**paths, "out": paths["out"] / "others"}
    paths["out"].mkdir()
    check["library"](paths, [*check["GOALS"], "RankAudit", "RankingStatementV11"])
    closure = runpy.run_path(str(HERE.parent / "v11/build.py"))
    closure["ROOTS"][:0] = [HERE.parent / "v11_rank", HERE, HERE.parent / "v11_cert"]
    closure["ROOTS"].append(HERE.parents[1] / "generic")
    paths["ranker"] = runpy.run_path(str(HERE / "native.py"))["link"](
        paths["build"] / "src", paths["build"] / "lib", sorted(closure["closure"](["RankHint"])), paths["out"] / "native",
        paths["lean"], main=("RankHint", "F0.V11.Sym.Make.rankMain"))
    small = dict(adds="-", constraints="-", states="-", hint="-", options="-", each="8")
    progress = check["Progress"](dict(
        small, entry="formal/experimental/f0/frontend/v11_progress/controls/countdown.spock", model="holds",
        exclusions="properties@3,fairness@4", proposal="controls/countdown.json", functions="-"), paths)
    ranking = rank["Ranking"](dict(
        small, entry="formal/experimental/f0/frontend/v11_rank/controls/countdown.spock", model="finishes", ranking="0",
        exclusions="fairness@2,properties@4,rankings@5", open="-"), {**paths, "out": paths["out"] / "native"})
    audits, found = Audits(paths), []
    for model, module, root, claim in ((progress, "Settled", "settled", "ProgressStatementV11.Claim"),
                                       (ranking, "Proof", "result", "RankingStatementV11.Claim")):
        model.prove()
        said = audits.report(model, "OtherGeneral", module, root, needs="[]")
        need(said["verdict"] == "unclassified" and not said["credit"] and claim in said["reasons"][0], f"{claim}: {said}")
        found.append(f"unclassified\ta proof of {claim}: is no claim whose certificates are followed")
    says = "ProgressStatementV11.Claim " + progress.statement_of().format("[] ")
    for writer in ("", "RankHint", "ProgressHint"):
        # An older check of the audit fires first, because these writers import a search. So ask the rule itself.
        name = f"With{writer or 'Nothing'}"
        audits.lean(progress.dir, name, "import Settled\n" + (f"import {writer}\n" if writer else "") +
                    f"{prove['HEADER']}\ntheorem bad : {says} := _root_.settled\n")
        said = audits.lean(progress.dir, f"{name}Writers", f"import {name}\nimport SymAudit\nopen Lean\n"
                           "#eval show F0029.B0.V1.Inventory.Inspect Unit from do\n"
                           '  logInfo m!"WRITERS {← writersBelow (← getEnv) `bad}"\n')
        names = re.search(r"WRITERS \[(.*?)\]", said, re.S)
        need(names is not None and (writer in re.split(r",\s*", names[1]) if writer else not names[1]), f"{name}: {said}")
        found.append(f"rejected\ta proof that imports {writer}" if writer else "accepted\tthe same proof without a writer")
    return found


def renamed(paths: dict[str, Path], audits: Audits, model: Any) -> str:
    """The same source under other names, of the file as well."""
    text = SOURCE.read_text()
    text = text[:text.index("model marks_wide")]
    for old, new in RENAMED.items():
        text = re.sub(rf"\b{old}\b", new, text)
    place = paths["out"] / "renamed/other.spock"
    place.parent.mkdir()
    place.write_text(text)
    other = proved({**paths, "out": place.parent}, row("another", str(place)))
    first, second = (audits.report(m, "NameGeneral", "Proof", "result") for m in (model, other))
    need(first == second, f"other names have another report: {first} and {second}")
    return "the same\tmarks_small under other names"


def controls(paths: dict[str, Path]) -> None:
    audits = Audits(paths)
    audits.lean(paths["out"], "Window", (HERE / "controls/Window.lean").read_text())
    entry = str(SOURCE.relative_to(prove["ROOT"]))
    with ThreadPoolExecutor(4) as pool:
        names = list(dict.fromkeys(c.model for c in FOUND + MADE))
        models = dict(zip(names, pool.map(lambda m: proved(paths, row(m, entry)), names)))
        libraries = dict(zip(RULES, pool.map(audits.without, RULES)))
        for line in pool.map(lambda c: judged(audits, models[c.model], c, libraries), FOUND + MADE):
            print(line, flush=True)
    need({c.rule for c in FOUND + MADE} - {""} == set(RULES), "a rule that no control takes out")
    for line in [*roots(audits, models["marks_small"]), renamed(paths, audits, models["marks_small"]),
                 *others(paths)]:
        print(line, flush=True)
    print(len(FOUND + MADE), "certificates,", len(RULES), "rules taken out")


def targets(paths: dict[str, Path], names: list[str]) -> None:
    """What the audit says of these models. It asks for the roots with step properties and refinements as well."""
    audits = Audits(paths)
    rows = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}
    need(set(names) <= set(rows), "not in targets.tsv")
    for name in names:
        found = audits.report(proved(paths, rows[name]), "General", "Proof", "result")
        print(f"{name}\t{json.dumps(found)}", flush=True)


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:6], strict=True)}
    paths["out"].mkdir(parents=True)
    if sys.argv[6:]:
        targets(paths, sys.argv[6:])
    else:
        controls(paths)


if __name__ == "__main__":
    main()
