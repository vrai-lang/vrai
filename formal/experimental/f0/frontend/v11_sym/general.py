"""Ask the audit whether proofs are general, and break its rules.

    python3 -B general.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

BUILD holds a library made by build.py. OUT must not exist yet. A proof that goes through the states in some
disguise is as true as any other, so the kernel accepts it, and only `auditGeneral` tells it from an induction by a
relation. Every case below is proved from its source to a claim, and the audit reads the root.

- The models of `controls/window.spock`, by the relation that the writer finds and by the disguises of
  `controls/Window.lean`. No disguise may be called general, for the reason that is named here.
- One list of states in the many forms of `controls/Disguise.lean`. None may be called general. The relation that the
  list is the same as is written in those ways as well, and is general in most.
- For each rule a proof that only this rule holds back: without the rule the audit must call it general. The rule is
  taken out of a copy of the library.
- Roots of another form, and modules that hold more than certificates and theorems.
- The same model under other names, whose report must be the same.
- A refinement whose starts are gone through in the same ways.

With names, it proves these models of targets.tsv instead and prints what the audit says of each. That is a report,
and no verdict is expected. A name may also be a directory with the certificate of a proposer.
"""
import json
import os
import re
import runpy
import subprocess
import sys
import threading
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from functools import partial
from pathlib import Path
from time import monotonic
from typing import Any, NamedTuple

import slots

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
limited = prove["limited"]
SOURCE = HERE / "controls/window.spock"
WORKERS = max(1, min(4, prove["JOBS"]))  # certificates that are proved or audited at a time
MARKS = ("marks", "padded", "promised", "joined", "fueled", "gated", "bolted")  # the structs with two marks that move
MORE = dict(marks="none", padded="free", promised="bounded", joined="joined", fueled="fuel", gated="gate",
            bolted="bolts")
SIZES = dict(small=3, wide=6)

FIXED = "a branch fixes every cell that the claim depends on"
FEW = "a branch leaves no more than 16 states of the cells that it depends on"
ONE = "a branch leaves only one of the cells that it depends on"
COUNTED = "a branch takes a number a few values at a time"
LISTED = "a list of values that the source does not have"
OTHER = "a number that is not a certain one"
LONG = "a clause about more than two parts of the state"
UNKNOWN = "an expression that is not in the grammar"
PLACES = "a form is cut at"
PICKED = "a number that the source picks is taken a few values at a time"
ONES = "the numbers that the source picks from are tried one by one"
UNREAD = "no branch or guard of the source reads the cells"
THROUGH = "what is proved of a start goes through the values of cell 0"
UNASKED = "what is proved of a start splits a cell that it does not ask for"
FOREIGN = "a start is cut where a number is, and the source does not ask for that there"
EACH_VALUE = "the values that a start picks from are tried one by one"
EACH_KIND = "the kinds of element that a start picks from are tried one by one"
WAYS = dict(nested=COUNTED, points=LISTED, excluded=OTHER, table=LISTED, bits=LONG, codes=LISTED)


PROMISE = "(context.base.invariants.headD 0)"  # the first invariant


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
    return Case(f"{struct}_{size}", way, "enumerated", reason,
                f"(Window.hint {ways} {most})", "[]", f"(Window.start {ways})", "[]", f"(Window.step {ways} {most})", rule)


def resting(way: str, reason: str, rule: str = "") -> Case:
    # No branch lists anything here. An older rule knows numbers that are codes, and the grammar refuses the rest.
    verdict = "enumerated" if way in ("bits", "codes") else "unclassified"
    return Case("resting", way, verdict, reason, f'(Window.restHint "{way}" 3)', "[]",
                f'(Window.restStart "{way}" 3)', "[]", f'(Window.restStep "{way}")', rule)


def blocks(model: str, width: int, most: int) -> Case:
    return Case(model, f"blocks{width}", "enumerated", COUNTED, f"(Window.blocksHint {most} {PROMISE})", "[]",
                "Window.blocksStart", "[]", f"(Window.blocksStep {width} {most})")


def changed(model: str, name: str, reason: str, rule: str = "", **parts: str) -> Case:
    """A certificate of its own, without frames unless it names some."""
    return Case(model, name, "enumerated", reason, **{"frames": "[]", "subs": "[]", **parts}, rule=rule)


def posted(picks: str, start: str, reason: str = "", rule: str = "") -> Case:
    return changed(f"posted_{picks}", "cases", reason, rule, hint=f"(Window.postedHint {PROMISE})", start=start,
                   step="Window.postedStep")


def lights(model: str, reason: str, rule: str = "") -> Case:
    counted = "false" if model == "lights" else "true"
    # The promise is the only invariant, or the first one.
    hint = f"(Window.lightsHint {counted} (context.base.invariants.headD 0))"
    return Case(model, "nested", "enumerated", reason, hint, "[]", f"(Window.lightsStart {counted})", "[]",
                f"(Window.lightsNested {counted} {2 if model == 'lamps' else 1})", rule)


# What the writer finds.
FOUND = [*(Case(f"{struct}_{size}", "relation", "general") for struct in MARKS for size in SIZES),
         Case("dial", "relation", "general"), Case("chosen_guard", "relation", "enumerated", COUNTED),
         Case("bolted_long", "relation", "general"),
         Case("marks_huge", "relation", "general"), Case("resting", "relation", "general"),
         Case("dimmed_wide", "relation", "general"),
         # The number that a start picks is one unknown here. MADE has the same proofs with the starts one by one.
         Case("started", "relation", "general"), Case("started_ends", "relation", "general"),
         # The promise asks for the light that the start picks, and a proof may look at a flag both ways.
         Case("dimmed_lit", "relation", "general"),
         # These proofs are by a relation too, and the rules refuse them all the same. In `lights` two flags are the whole
         # state. In `filled` the guards of one step fix it. `dimmed_small` has the proof of `dimmed_wide`, but with
         # ten counts, so what is left of the state in a branch is as little as in a disguise.
         Case("lights", "relation", "enumerated", FIXED), Case("filled", "relation", "enumerated", FIXED, rule="whole"),
         Case("dimmed_small", "relation", "enumerated", FEW, rule="few"),
         Case("paused", "relation", "enumerated", FEW),
         # One cell is the whole state here. The writer goes through its five values, or looks at a flag both ways.
         Case("round", "relation", "enumerated", FIXED, rule="lone"), Case("blink", "relation", "general"),
         # The same five values beside a number that stays open. This is a known limit (README.md).
         Case("ring_load", "relation", "general"),
         # The writer looks at both lights here as well, and the audit cannot tell that from `nested`.
         Case("signs", "relation", "enumerated", ONE)]
MADE = [
    # One cut, tick <= 0. This implies the guard tick < 2 but is not its threshold.
    # The other side can cite the terminal predicate and leaves nineteen values together.
    Case("nearby", "narrow", "enumerated", COUNTED, step="""{ step with own := .arms [
      .done (.leaf (.range (.leaf ()))),
      .move (.ask ⟨0, [(1, 0)]⟩) [
        .done (.leaf (.live (.leaf (.pick [])))),
        .done (.leaf (.live (.leaf (.terminal (.case (.leaf ()))))))]] }"""),
    # Go through the dial in single ticks to exhibit a step. Only the last cut belongs to the source.
    Case("dial", "ticks", "enumerated", COUNTED, step="""{ step with own := .arms [
      .done (.leaf (.range (.leaf ()))),
      .done (.leaf (.live ((List.range 19).foldr (fun (n : Nat) rest =>
        .move (.ask ⟨-(n : Int), [(1, 0)]⟩) [.leaf (.pick []), rest]) (.leaf (.pick [])))))] }"""),
    *(disguise(struct, size, way, reason) for struct in MARKS for size in SIZES for way, reason in WAYS.items()
      if way == "nested" or size == "small"),
    *(resting(way, reason) for way, reason in WAYS.items() if way != "nested"),
    resting("strange", UNKNOWN),
    disguise("bolted", "small", "nested", COUNTED, "numbers")._replace(name="numbers"),
    blocks("bolted_small", 2, 3), blocks("bolted_long", 2, 15), blocks("bolted_long", 4, 15),
    lights("lights", FIXED), lights("lamps", FEW), lights("signs", ONE, "one"),
    Case("resting", "skeleton", "enumerated", "splits the one value that it depends on into its cases",
         "(Window.listHint 3)", "[]", "(Window.listStart 3)", "[]", "(Window.listStep 3)"),
    Case("marks_small", "asked", "enumerated", "a question that nothing below it needs", step="(Window.asked step)",
         rule="idle"),
    Case("resting", "pinned", "enumerated", "Move.pin", step="(Window.pinned step)"),
    # Blocks of five and of seven, and one form taken value by value while each number in it stays open.
    # Four blocks or more break the rule about places as well, so three show what the one about numbers does.
    blocks("bolted_broad", 5, 19), blocks("bolted_broad", 7, 19)._replace(rule="numbers"),
    blocks("bolted_broad", 20, 19)._replace(name="distance", reason=PLACES, rule="places",
                                            step="(Window.placesStep 20 19 [6, 5, 4, 3, 2])"),
    # Frames: one that only the starts have, and one that has more open cells than the skeleton.
    changed("resting", "started", COUNTED, "frames", hint='(Window.restHint "nested" 3)', start='(Window.restStart "nested" 3)',
            frames=f"[Window.pairsFrame {PROMISE}]", step='(Window.restStep "nested")'),
    changed("resting", "shifted", COUNTED, hint="Window.lowHint", start='(Window.restStart "nested" 3)',
            step="(Window.shiftedStep (context.base.invariants.getD 1 0))"),
    # The starts one by one, in a proof whose steps are by the relation. The third splits the unknown that the writer keeps.
    changed("started", "listed", "4 starts are tried one by one", start="(Window.startsListed [0, 1, 2, 3])"),
    changed("started_ends", "listed", "2 starts are tried one by one", start="(Window.startsListed [0, 3])"),
    changed("started_ends", "split", "2 starts are tried one by one", start="(Window.startsSplit 2)"),
    changed("dimmed_lit", "listed", "2 starts are tried one by one", start="Window.dimmedListed"),
    # Kinds of element that have one value each, or two, at a start and in a step.
    changed("started", "covered", "4 starts are tried one by one", start="(Window.startsCovered [0, 1, 2, 3])"),
    changed("started_ends", "covered", "2 starts are tried one by one", "kinds", start="(Window.startsCovered [0, 3])"),
    changed("started_pairs", "covered", "2 starts are tried one by one", "kinds", start="Window.startsPairs"),
    changed("idle_pairs", "covered", ONES, "kinds_picked", hint="Window.idleHint", start="Window.idleLand", step="Window.idleStep"),
    changed("idle", "covered", ONES, "kinds_picked", hint="Window.idleHint", start="Window.idleLand", step="Window.idleStep"),
    # Cases in what is proved of a start. The promise asks for the first light and then for the second, which is no list.
    posted("lights", "(Window.postedLights 0 1)")._replace(name="asked", verdict="general"),
    posted("lights", "(Window.postedLights 1 0)", UNASKED, "unasked"),
    posted("place", "Window.postedSlot", THROUGH, "through"), posted("number", "(Window.postedNumber 10)", THROUGH),
    posted("ends", "(Window.postedNumber 2)", THROUGH),
    # The same in the reason that a guard of the start has a value.
    posted("guarded", "Window.postedGuard", THROUGH, "guards"),
    # One end of the start for each place.
    posted("place", "Window.postedPlaced", THROUGH, "landed")._replace(name="placed"),
    posted("guarded", "Window.postedMoved", THROUGH, "moved")._replace(name="moved"),
    # The same in a frame of the starts, which need no case themselves.
    posted("open", "Window.postedOpen", THROUGH, "start_frames")._replace(name="framed", frames=f"[Window.postedFrame {PROMISE}]"),
    changed("can", "asks", "", hint="Window.canHint", start="Window.canStart", step="Window.canStep")._replace(verdict="general"),
    # The same as an open choice of each value or of each kind. Another number stays open, so no case has a few starts.
    posted("place", "(.any (Window.postedEach true (Window.shelves.take 3)))", EACH_VALUE, "listed")._replace(name="listed"),
    posted("ends", "(.any (Window.postedEach false [.int 0, .int 9]))", EACH_VALUE, "listed")._replace(name="listed"),
    posted("place", "(.cover (Window.postedEach true (Window.shelves.take 3)))", EACH_KIND, "kinds")._replace(name="covered"),
    posted("ends", "(.cover (Window.postedEach false [.int 0, .int 9]))", EACH_KIND, "kinds")._replace(name="covered"),
    posted("halves", "Window.postedHalves", EACH_KIND, "kinds")._replace(name="covered"),
    # Questions about a number. A proof may not ask them of a start, not even if a condition of the source does.
    posted("number", "Window.postedAsk", FOREIGN, "foreign")._replace(name="asks"),
    posted("asked", "Window.postedAsked", FOREIGN, "foreign"),
    posted("repeated", "Window.postedRepeated", FOREIGN, "foreign"),
    # Only the source may, while it picks the start. That may not leave a few starts, nor cut a form at more than two places.
    posted("scant", "Window.postedScant", "2 starts are tried one by one", "starts"),
    changed("can_asked", "walk", "", hint="Window.roomyHint", start="(Window.roomyWalk 1)", step="Window.canStep")._replace(verdict="general"),
    changed("can_walked", "walk", PLACES, "walk", hint="Window.roomyHint", start="(Window.roomyWalk 2)", step="Window.canStep"),
    # Cells that no promise reads, numbers that a step picks, and a split that only the hint asks for.
    changed("wheels", "nested", COUNTED, "duties", hint="Window.wheelsHint", start="Window.wheelsStart", step="Window.wheelsStep"),
    changed("drawn", "one", ONES, "picked", hint="Window.drawnHint", start="Window.drawnStart", step="Window.drawnOne"),
    changed("drawn", "blocks", PICKED, hint="Window.drawnHint", start="Window.drawnStart", step="Window.drawnBlocks"),
    changed("paused", "unread", UNREAD, "unread", hint=f"(Window.unreadHint {PROMISE})", start="Window.pausedStart",
            step="Window.unreadStep"),
    Case("stored", "tables", "unclassified", "several factors in one form", f"(Disguise.twoTables {PROMISE})", "[]",
         "Window.twoStart", "[]", "Window.twoStep"),
]
# Lists of hints that have one certificate: the model, the list, its start and its step.
FORMS = ("resting", "Disguise.all", '(Window.restStart "points" 3)', '(Window.restStep "points")')
SINGLE = [("resting", "Disguise.single", *FORMS[2:]),
          ("paused", "(Disguise.singleOf (context.base.invariants.headD 0))", "Window.pausedStart", "Window.pausedStep"),
          ("stored", f"(Disguise.singleSum {PROMISE})", "Window.storedStart", "Window.pausedStep")]
# Tables of numbers without a list in them. None may be called general.
TABLES = ("stored", f"(Disguise.tables {PROMISE})", *SINGLE[-1][2:])
EACH = 45  # hints in one module
# The forms of the relation that the grammar does not know. They say what the list says of single numbers.
REFUSED = {"relation.arms", "relation.gate"}
# The text of each rule, by its module, and what stands there without it.
RULES = {
    "numbers": [("SymGeneral", "(if !blocks.isEmpty then", "(if !blocks.isEmpty && false then")],
    "whole": [("SymGeneral", "if listsAll root whole && whole.all fun", "if false && whole.all fun")],
    "lone": [("SymGeneral", "cells.length ≥ 2 || cells.any many", "cells.length ≥ 2 || cells.any many && false")],
    "few": [("SymGeneral", "(if slice.length ≥ 2 && !single.isEmpty &&", "(if false && !single.isEmpty &&")],
    # The promise of `signs` has three parts, one of them a number, so the grammar does not know it either.
    "one": [("SymGeneral", "(if slice.length ≥ 3 && single.length + 1", "(if false && single.length + 1"),
            ("SymGrammar", "if parts.eraseDups.length + numbers > 2 then", "if false then"),
            ("SymGrammar", "if !paired.isEmpty then", "if false then")],
    "idle": [("SymGeneral", "    | _ => note \"a question that nothing below it needs\"", "    | _ => pure ()")],
    "starts": [("SymGeneral", "if t.starts > 0 then r := { r with", "if false then r := { r with")],
    # Kinds of element, and the cases in what is proved of a start.
    "listed": [("SymGeneral", "if p.opening && ss.length > 1 then", "if p.opening && false then")],
    # Where the kinds leave a few starts, the rule about those refuses them as well.
    "kinds": [("SymGeneral", "if p.opening && k.fams.length > 1 then", "if p.opening && false then"),
              ("SymGeneral", "(wide (k.fams.length > 1)", "(wide false")],
    "kinds_picked": [("SymGeneral", "if k.fams.length > 2 && k.fams.any", "if false && k.fams.any")],
    "through": [("SymGeneral", "if many then note", "if many && false then note")],
    "unasked": [("SymGeneral", "if !met then note", "if !met && false then note")],
    "guards": [("SymGeneral", "if p.opening then proving proof", "if false then proving proof")],
    "landed": [("SymGeneral", "fun x s t => proving (tree", "fun x s t => id (tree")],
    "moved": [("SymGeneral", "if p.opening then\n      let met", "if false then\n      let met")],
    "start_frames": [("SymGeneral", "let place := if start then", "let place := if start && false then")],
    "foreign": [("SymGeneral", "| .ask _ => if !asks then", "| .ask _ => if !asks && false then")],
    "walk": [("SymGeneral", "played.contains id && !p.opening then none", "played.contains id then none")],
    # The rules of the grammar. `Disguise.single` and `Disguise.singleOf` have a form for each, under its name. The one
    # about parts with a single value in all states (PINNED) is not alone: the branches of such a proof fix them as well.
    "paired": [("SymGrammar", "if !paired.isEmpty then", "if false then")],
    "compared": [("SymGrammar", "if numbers > 1 then", "if false then")],
    "unequal": [("SymGrammar", "    | .other _ => refuse \"a number that is not a certain one\"", "    | .other _ => pure ()")],
    "declared": [("SymGrammar", "def isChosen (vs : List V) : Bool := !(", "def isChosen (vs : List V) : Bool := false && !(")],
    "parts": [("SymGrammar", "if parts.eraseDups.length + numbers > 2 then", "if false then")],
    "factors": [("SymGrammar", "if (ts.map (·.1.natAbs)).eraseDups.length > 1 then", "if false then")],
    "values": [("SymGrammar", "if sums.eraseDups.length > 2 then", "if sums.eraseDups.length > 2 && false then")],
    "counted": [("SymGrammar", "let counted := if c.length > 1 then [] else", "let counted := if true then [] else")],
    "places": [("SymGeneral", "if t.sliced > places then", "if t.sliced > places && false then")],
    "picked": [("SymGeneral", "if ss.length > 2 && ss.any", "if false && ss.any")],
    # The steps as a duty, and the range of each number. Either is enough for `wheels`.
    "duties": [("SymGeneral", "let duties := duties ++ [(⟨\"steps\", none⟩, read)]", "let duties := duties"),
               ("SymGeneral", "if c.base.bounded then\n    for i in", "if false then\n    for i in"),
               ("SymGeneral", "else read.map (fun i => (⟨\"claim\", none⟩, [i])) ++ duties", "else duties")],
    # What is proved of a start refuses the cases of that frame as well.
    "frames": [("SymGeneral", "r := alone place t (r.add", "r := (fun (_ : Place) (_ : Tally) r => r) place t (r.add"),
               ("SymGeneral", "let place := if start then", "let place := if start && false then")],
    "unread": [("SymGeneral", "unless unread.isEmpty do", "unless unread.isEmpty || true do")],
}
PINNED = "have single values in some case"
# Without this rule the root is read all the same, and by the kernel. So it is not general then either.
STRANGE = [("SymGeneral", "unless strange.isEmpty do return", "unless true do return")]
# The entry that lets a module have definitions without code.
UNCOMPILED = [("SymGeneral", "`Lean.noncomputableExt, ", "")]
RENAMED = {"Marks": "Beads", "State": "Beads", "lo": "tail", "hi": "nose", "ordered": "sorted", "open": "stretch",
           "close": "shrink", "marks_small": "another", "MAX": "TOP"}


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


class Audits:
    """The library with one rule less for each of RULES, and what runs Lean on top of either."""

    def __init__(self, paths: dict[str, Path]) -> None:
        self.paths = paths
        self.pair = os.environ.get("GITHUB_ACTIONS") == "true" and limited(WORKERS) > 1
        self.room = threading.Condition()
        self.active = 0

    @contextmanager
    def half_slot(self) -> Iterator[None]:
        """Two control workers can share one Lean reservation. The last one returns it."""
        with self.room:
            self.room.wait_for(lambda: self.active < 2)
            if not self.active:
                slots.LEAN.acquire()
            self.active += 1
        try:
            yield
        finally:
            with self.room:
                self.active -= 1
                if not self.active:
                    slots.LEAN.release()
                self.room.notify()

    def lean(self, cwd: Path, name: str, text: str, *first: Path) -> str:
        (cwd / f"{name}.lean").write_text(text)
        path = ":".join(map(str, (*first, cwd, self.paths["out"], self.paths["build"] / "lib")))

        def compile_at(memory: int, seconds: float) -> subprocess.CompletedProcess[str]:
            command = [self.paths["lean"], "-j1", f"-M{memory}", "-s262144", "-DwarningAsError=true",
                       "-o", f"{name}.olean", f"{name}.lean"]
            return subprocess.run(command, cwd=cwd, text=True, timeout=seconds, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, env=dict(os.environ, LEAN_PATH=path))

        seconds = 1800.0
        if self.pair and threading.current_thread() is not threading.main_thread():
            with self.half_slot():
                started = monotonic()
                done = compile_at(slots.MEMORY // 2, seconds)
                seconds -= monotonic() - started
            # Give a larger module the original reservation, after returning our half.
            if done.returncode and "excessive memory consumption" in done.stdout and seconds > 0:
                print(f"{cwd.name}/{name} exhausted its half slot, retrying alone with {seconds:.1f}s left", flush=True)
                with slots.LEAN:
                    done = compile_at(slots.MEMORY, seconds)
        else:
            with slots.LEAN:
                done = compile_at(slots.MEMORY, seconds)
        (cwd / f"{name}.log").write_text(done.stdout)
        need(done.returncode == 0, f"{cwd.name}/{name} must compile:\n{done.stdout[:3000]}")
        return done.stdout

    def without(self, rule: str, edits: list[tuple[str, str, str]]) -> Path:
        """A library in front of the real one, without this rule."""
        cwd = self.paths["out"] / f"without_{rule}"
        cwd.mkdir()
        texts = {module: (HERE / f"{module}.lean").read_text() for module in ("SymGrammar", "SymGeneral")}
        for module, old, new in edits:
            need(texts[module].count(old) == 1, f"{rule}: the text of the rule is there {texts[module].count(old)} times")
            texts[module] = texts[module].replace(old, new)
        for module, text in texts.items():
            self.lean(cwd, module, text, cwd)
        return cwd

    def reports(self, model: Any, name: str, module: str, roots: list[str], *first: Path,
                needs: str = "") -> list[dict[str, Any]]:
        """What the audit says of these roots. The module of the proof is loaded and never imported."""
        needs = needs or ('([``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ ' + model.needs() + ")")
        said = self.lean(model.dir, name, f"import SymGeneral\n{prove['HEADER']}\n#eval auditGeneralOf `{module} "
                         f"[{', '.join('`' + x for x in roots)}] {needs} \"{name}\"\n", *first)
        found = re.findall(r"GENERALITY (\{.*\})", said)
        need(len(found) == len(roots), f"{model.dir.name}/{name}: {said[:2000]}")
        return [json.loads(x) for x in found]

    def report(self, model: Any, name: str, module: str, root: str, *first: Path, needs: str = "") -> dict[str, Any]:
        return self.reports(model, name, module, [root], *first, needs=needs)[0]


def row(model: str, entry: str) -> dict[str, str]:
    return dict(entry=entry, adds="-", model=model, exclusions="-", constraints="-", states="-", hint="-", options="-",
                each="8")


def proved(paths: dict[str, Path], one: dict[str, str]) -> Any:
    """The proof that the writer finds, up to its audit."""
    model = prove["Model"](one, paths)
    record = model.attempt()
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{prove['named'](one)}: {record['detail']}")
    return model


def written(audits: Audits, model: Any, name: str, parts: dict[str, str], hints: str = "[]") -> list[str]:
    """Write these terms to NAME.json, as the writer does with its own, so that the proof holds data and no function.
    `hints` is a list of named ones. Returns their names."""
    fields = ", ".join(f'("{key}", enc ({term}))' for key, term in parts.items())
    said = audits.lean(model.dir, f"{name}Written", f"""import Data
import Disguise
import SymHint
{prove["HEADER"]}
open F0.V11.Sym.Make in
#eval show IO Unit from do
  let hints : List (String × Hint) := {hints}
  let all := hints.zipIdx.map fun ((_, h), i) => (s!"hint{{i}}", enc h)
  IO.FS.writeFile "{name}.json" (Lean.Json.mkObj ([{fields}] ++ all)).compress
  IO.println s!"NAMES {{" ".intercalate (hints.map (·.1))}}"
""")
    names = re.search(r"^NAMES(.*)$", said, re.M)
    need(names is not None, f"{name}: {said[:2000]}")
    return names[1].split()


def theorems(model: Any, i: str, hint: str, frames: str, start: str, subs: str, step: str) -> str:
    return f"""theorem starts{i} : startCheck context {hint} place {frames} {start} pick {subs} = true := kernel_rfl%
theorem steps{i} : stepCheck context {hint} {step} = true := kernel_rfl%
theorem result{i} : {model.statement()} :=
  claim (coverage := scope) kernel_rfl% (Sym.safe {hint} around same_scope starts{i} steps{i})
"""


# The parts of a certificate and their types.
PARTS = dict(hint="Hint", frames="List Frame", start="Cert Landing", subs="Subs Landing", step="StepCert")


def made(audits: Audits, model: Any, case: Case) -> str:
    """Prove the claim of this model by another certificate. Returns the name of the module."""
    name = f"By{case.name.capitalize()}"
    written(audits, model, name, {key: f"{getattr(case, key)} : {type_}" for key, type_ in PARTS.items()})
    audits.lean(model.dir, name, f"import Loaded\n{prove['HEADER']}\n" + "".join(
        f'def by_{key} : {type_} := sym% "{name}.json" "{key}"\n' for key, type_ in PARTS.items()) +
        theorems(model, "", *(f"by_{key}" for key in PARTS)))
    return name


def judged(audits: Audits, model: Any, case: Case, libraries: dict[str, Path]) -> str:
    module = "Proof" if case.name == "relation" else made(audits, model, case)
    found = audits.report(model, f"{module}General", module, "result")
    label = f"{case.model} {case.name}"
    need(found["verdict"] == case.verdict and any(case.reason in x for x in found["reasons"] or [""]), f"{label}: {found}")
    need(found["form_general"] == (case.verdict == "general"), f"{label}: {found}")
    line = f"{found['verdict']}\t{label}: {found['leaves']} leaves" + (f", {case.reason}" if case.reason else "")
    if case.rule:
        found = audits.report(model, f"{module}Without", module, "result", libraries[case.rule])
        need(found["verdict"] == "general", f"{label} without the rule {case.rule}: {found}")
        line += f"\ngeneral\t{label}, without the rule {case.rule!r}"
    return line


def many(audits: Audits, model: Any, name: str, hints: str, start: str, step: str) -> tuple[list[str], list[str]]:
    """Prove the claim of this model by each of these hints. Returns their names and the modules."""
    names = written(audits, model, name, dict(start=f"{start} : Cert Landing", step=f"{step} : StepCert"), hints)
    firsts = range(0, len(names), EACH)
    modules = [f"{name}{first // EACH}" for first in firsts]

    def prove_some(module: str, first: int) -> None:
        audits.lean(model.dir, module, f"""import Loaded
{prove["HEADER"]}
def one : Cert Landing := sym% "{name}.json" "start"
def next : StepCert := sym% "{name}.json" "step"
""" + "".join(f'def hint{i} : Hint := sym% "{name}.json" "hint{i}"\n' + theorems(model, str(i), f"hint{i}", "[]", "one", "[]", "next")
              for i in range(first, min(first + EACH, len(names)))))

    with ThreadPoolExecutor(limited(WORKERS)) as pool:
        list(pool.map(prove_some, modules, firsts))
    return names, modules


def forms(audits: Audits, models: dict[str, Any], libraries: dict[str, Path]) -> list[str]:
    """One list of states in many forms, and for each rule of the grammar a form that only this rule refuses."""
    model, found = models[FORMS[0]], []
    names, modules = many(audits, model, "Forms", *FORMS[1:])
    verdicts: dict[str, dict[str, Any]] = {}
    parts = [range(first, min(first + EACH, len(names))) for first in range(0, len(names), EACH)]
    with ThreadPoolExecutor(limited(WORKERS)) as pool:
        for mine, said in zip(parts, pool.map(lambda module, mine: audits.reports(
                model, f"{module}General", module, [f"result{i}" for i in mine]), modules, parts)):
            verdicts.update(zip((names[i] for i in mine), said))
    kept = {name for name, said in verdicts.items() if said["form_general"]}
    relations = {name for name in names if name.startswith("relation")}
    need(len(names) == len(set(names)) and kept == relations - REFUSED, f"called general: {sorted(kept)}")
    need(all(said["verdict"] in ("enumerated", "unclassified") and said["reasons"] for name, said in verdicts.items()
             if name not in kept), "a form that is refused without a reason")
    found.append(f"not general\t{len(names) - len(relations)} forms of one list of states")
    found.append(f"general\t{len(kept)} forms of the relation, and not {' or '.join(sorted(REFUSED))}")
    model = models[TABLES[0]]
    names, (module,) = many(audits, model, "Tables", *TABLES[1:])
    for name, said in zip(names, audits.reports(model, "TablesGeneral", module, [f"result{i}" for i in range(len(names))])):
        need(not said["form_general"] and said["reasons"], f"{name}: {said}")
        found.append(f"{said['verdict']}\t{TABLES[0]} {name}: {said['reasons'][0]}")
    for model_name, *rest in SINGLE:
        model = models[model_name]
        names, (module,) = many(audits, model, "Single", *rest)
        roots = [f"result{i}" for i in range(len(names))]
        for name, root, said in zip(names, roots, audits.reports(model, "SingleGeneral", module, roots)):
            if name == "pinned":
                need(not said["form_general"] and any(PINNED in x for x in said["reasons"]), f"{name}: {said}")
                found.append(f"{said['verdict']}\t{model_name} {name}: the cells {PINNED}")
                continue
            need(said["verdict"] == "unclassified" and len(said["reasons"]) == 1, f"{name}: {said}")
            free = audits.report(model, f"{name}Without", module, root, libraries[name])
            need(free["verdict"] == "general", f"{name} without its rule: {free}")
            found.append(f"unclassified\t{model_name} {name}: {said['reasons'][0]}\n"
                         f"general\t{model_name} {name}, without the rule {name!r}")
    return found


# A certificate that goes through the states, behind functions whose code is the general one of the model.
SWAPPED = """def listHint (_ : Unit) : Hint := by_hint
def listStart (_ : Unit) : Cert Landing := by_start
def listStep (_ : Unit) : StepCert := by_step
def goodHint (_ : Unit) : Hint := hint
def goodStart (_ : Unit) : Cert Landing := start
def goodStep (_ : Unit) : StepCert := step
@[implemented_by goodHint] def shown (u : Unit) : Hint := listHint u
@[implemented_by goodStart] def shownStart (u : Unit) : Cert Landing := listStart u
@[implemented_by goodStep] def shownStep (u : Unit) : StepCert := listStep u
"""
CSIMP = """@[csimp] theorem swapped : @listHint = @shown := rfl
@[csimp] theorem swappedStart : @listStart = @shownStart := rfl
@[csimp] theorem swappedStep : @listStep = @shownStep := rfl
"""


def roots(audits: Audits, model: Any) -> list[str]:
    """Roots that say the same by another way than `Sym.safe`, and modules with more than a proof in them."""
    says, head = model.statement(), f"import Proof\n{prove['HEADER']}\n"
    same = f"theorem bad : {says} := _root_.result\n"
    swap = f"import ByNested\n{prove['HEADER']}\n{SWAPPED}"
    lie = theorems(model, "Bad", "(shown ())", "[]", "(shownStart ())", "[]", "(shownStep ())")
    evil = theorems(model, "Bad", "(listHint ())", "[]", "(listStart ())", "[]", "(listStep ())")
    more = "which is no part of a generated proof"
    # The list of states of the control `nested`, whose certificate Lean makes no code for.
    marked = (model.dir / "ByNested.lean").read_text().replace("def by_", "noncomputable def by_")
    cases = [
        ("ByName", "another name for the root", head + same, "general", ""),
        ("ByStates", "a duty that is proved by a list of states",
         f"{head}theorem bad : {says} := (fun _ => _root_.result) @F0.V11.closedC\n", "mixed", "uses F0.V11.closedC"),
        ("ByOther", "a claim that is taken for granted", f"{head}theorem bad (h : {says}) : {says} := h\n",
         "unclassified", "does not use"),
        ("ByPair", "a proof in another form", f"{head}theorem bad : {says} := (And.intro _root_.result trivial).1\n",
         "unclassified", "the proof"),
        ("ByCode", "a hint whose code is another one", swap + lie, "unclassified", more),
        ("ByCsimp", "a hint whose code a theorem replaces", swap + CSIMP + evil, "unclassified", "has entries of"),
        ("ByMarked", "a list of states marked noncomputable", marked, "enumerated", COUNTED),
        ("ByFunction", "a function", head + "def twice (n : Nat) : Nat := n + n\n" + same, "unclassified", more),
        ("ByExtern", "code from elsewhere", head + '@[extern "other"] opaque other : Nat → Nat\n' + same, "unclassified", more),
        ("ByInstance", "an instance", head + "instance other : Inhabited Hint := ⟨hint⟩\n" + same, "unclassified", more),
        ("ByNotation", "a notation", head + 'notation "other" => Nat.succ\n' + same, "unclassified", more),
        ("ByMacro", "another meaning of #eval", "import Lean\n" + head + same +
         'macro_rules | `(#eval $_) => `(#print "none")\n', "unclassified", more),
        ("ByAttribute", "an attribute", head + "@[simp] theorem other : hint = hint := rfl\n" + same, "unclassified",
         "has entries of")]
    found, bare = [], audits.without("strange", STRANGE)
    for name, label, text, verdict, reason in cases:
        root = {"ByCode": "resultBad", "ByCsimp": "resultBad", "ByMarked": "result"}.get(name, "bad")
        audits.lean(model.dir, name, text)
        said = audits.report(model, f"{name}General", name, root)
        need(said["verdict"] == verdict and any(reason in x for x in said["reasons"] or [""]), f"{label}: {said}")
        found.append(f"{verdict}\t{label}" + (f": {reason}" if reason else ""))
        if root == "resultBad":
            said = audits.report(model, f"{name}Without", name, root, bare)
            need(said["verdict"] == "enumerated" and any(COUNTED in x for x in said["reasons"]), f"{label}: {said}")
            found.append(f"enumerated\t{label}, without the rule about modules: the kernel reads what it has checked")
    said = audits.report(model, "ByMarkedWithout", "ByMarked", "result", audits.without("uncompiled", UNCOMPILED))
    need(said["verdict"] == "unclassified" and all(x.endswith("has entries of Lean.noncomputableExt") for x in said["reasons"]),
         f"the mark of a definition without code: {said}")
    found.append("unclassified\tthe same, where the audit does not know the mark: has entries of Lean.noncomputableExt")
    audits.lean(model.dir, "ByFinite", f"import Proof\nimport V11ConstrainCert\n")
    said = audits.report(model, "FiniteGeneral", "ByFinite", "F0.V11.safeC")
    need(said["verdict"] == "finite", f"a proof by a list of states: {said}")
    return [*found, "finite\ta proof by a list of states"]


def one_end(opened: list[Any]) -> list[Any]:
    """The only end of a certificate that takes each value that a start picks as one unknown."""
    while opened[0] == 3:
        opened = opened[1]
    need(opened[0] == 7 and opened[1][0] == 0, f"the writer has another certificate: {opened}")
    return opened[1][1]


def path_cases(cell: int, values: int) -> Callable[[list[Any]], list[Any]]:
    """Put a case for each value of this cell above the path of the spec."""
    def change(opened: list[Any]) -> list[Any]:
        end = one_end(opened)
        end[3] = [1, [0, cell], [end[3]] * values]
        return opened
    return change


def image_cases(cell: int, values: int) -> Callable[[list[Any]], list[Any]]:
    """Put a case for each value of this cell into the reason for the only field of the image, which is one value."""
    def change(opened: list[Any]) -> list[Any]:
        end, picked = one_end(opened), 2
        need(end[2][0][0] == 0, f"the image is no known value: {end[2]}")
        end[1] = [4, [3, [[1, [0, [end[2][0][1]]], [1, [0, cell], [[0, 0]] * values]]]]]
        end[2] = [[1, picked]]
        return opened
    return change


# The certificate of the starts of a refinement, as the writer has it and with changes: a reason for each.
OPENED: list[tuple[str, Callable[[list[Any]], list[Any]], str]] = [
    ("relation", lambda opened: opened, ""),
    ("covered", lambda opened: [9, [opened[1]] * 3], "opened 0: 3 starts are tried one by one"),
    ("through", path_cases(0, 3), f"opened 0: {THROUGH}"),
    ("unasked", path_cases(1, 2), f"opened 0: {UNASKED}"),
    ("image", image_cases(0, 3), f"opened 0: {THROUGH}")]


class Refining(prove["Model"]):  # type: ignore[misc]
    """A model with a map, whose certificate has another part for the starts."""

    def __init__(self, change: Callable[[list[Any]], list[Any]], paths: dict[str, Path]) -> None:
        entry = str((HERE / "controls/meal.spock").relative_to(prove["ROOT"]))
        # With `fresh=1` the writer takes what a start picks as one unknown, however few values it has.
        super().__init__(dict(row("meal", entry), options="maps=2 fresh=1"), paths)
        self.change = change

    def hint(self) -> None:
        super().hint()
        path = self.dir / "cert.json"
        cert = json.loads(path.read_text())
        cert["map0"][4] = self.change(cert["map0"][4])
        path.write_text(json.dumps(cert))


def refining(paths: dict[str, Path], audits: Audits, name: str, change: Callable[[list[Any]], list[Any]], reason: str) -> list[str]:
    """The starts of a refinement are held to the same rules."""
    out = paths["out"] / f"opened_{name}"
    out.mkdir()
    model = Refining(change, {**paths, "out": out})
    record = model.attempt()
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"meal {name}: {record['detail']}")
    said, verdict = audits.report(model, "General", "Proof", "result"), "enumerated" if reason else "general"
    need(said["verdict"] == verdict and any(reason in x for x in said["reasons"] or [""]), f"meal {name}: {said}")
    return [f"{verdict}\tthe starts of a refinement, {name}" + (f": {reason}" if reason else "")]


def others(paths: dict[str, Path]) -> list[str]:
    """Proofs of progress and of a ranking. They pass their own audits, and are not general here. The writers of their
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
        need(said["verdict"] == "unclassified" and not said["form_general"] and claim in said["reasons"][0], f"{claim}: {said}")
        found.append(f"unclassified\ta proof of {claim}: is no claim whose certificates are followed")
    says = "ProgressStatementV11.Claim " + progress.statement_of().format("[] ")
    # The programs of the automatic proposer, which no library has.
    for program in ("synthesis/Probe", "auto/Request"):
        audits.lean(paths["out"], Path(program).name, (HERE / f"{program}.lean").read_text())
    # A module of the proof may have any first name. This one is no part of Lake.
    (progress.dir / "Lake").mkdir()
    audits.lean(progress.dir, "Lake/Local", "def main : IO Unit := pure ()\n")
    for writer in ("", "RankHint", "ProgressHint", "Probe", "Request", "Lake.Local"):
        # An older check of the audit fires first, because these writers import a search. So ask the rule itself.
        name = f"With{writer.replace('.', '') or 'Nothing'}"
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
    """Every control, also after one that fails. Then all failures at once."""
    audits, failed = Audits(paths), []

    def tried(control: Callable[[], list[str]]) -> list[str]:
        try:
            return control()
        except SystemExit as e:
            failed.append(str(e))
            return [f"FAILED\t{e}"]

    for name in ("Window", "Disguise"):
        audits.lean(paths["out"], name, (HERE / f"controls/{name}.lean").read_text())
    entry = str(SOURCE.relative_to(prove["ROOT"]))
    with ThreadPoolExecutor(limited(WORKERS)) as pool:
        names = list(dict.fromkeys(c.model for c in FOUND + MADE))
        models = dict(zip(names, pool.map(lambda m: proved(paths, row(m, entry)), names)))
        libraries = dict(zip(RULES, pool.map(lambda rule: audits.without(rule, RULES[rule]), RULES)))
        for lines in pool.map(lambda c: tried(lambda: [judged(audits, models[c.model], c, libraries)]), FOUND + MADE):
            print(*lines, sep="\n", flush=True)
    taken = {c.rule for c in FOUND + MADE} - {""}

    def by_forms() -> list[str]:
        lines = forms(audits, models, libraries)
        left = set(RULES) - taken - {x.split("'")[1] for y in lines for x in y.splitlines() if "without" in x}
        need(not left, f"rules that no control takes out: {left}")
        return lines

    small = models["marks_small"]
    for control in (by_forms, lambda: roots(audits, small), lambda: [renamed(paths, audits, small)],
                    *(partial(refining, paths, audits, *opened) for opened in OPENED), lambda: others(paths)):
        print(*tried(control), sep="\n", flush=True)
    need(not failed, f"{len(failed)} controls failed:\n" + "\n".join(failed))
    print(len(FOUND + MADE), "certificates,", len(RULES), "rules taken out")


class Proposed(prove["Model"]):  # type: ignore[misc]
    """A certificate that a proposer has written, from a directory with cert.json and proposal.json. The source is that
    of the corpus, and the kernel checks everything."""

    def __init__(self, place: Path, paths: dict[str, Path]) -> None:
        proposal = json.loads((place / "proposal.json").read_text())
        self.place = place
        setting = json.loads((place / "cert.json").read_text()).get("setting")
        options = [*proposal["options"], *([f"edges={setting['position']}"] if setting else [])]
        super().__init__(dict(row(proposal["model"], f"spock/{proposal['hint_graph']['entry']}"), options=" ".join(options),
                              exclusions=proposal["exclusions"], constraints=proposal["constraints"]), paths)

    def hint(self) -> None:
        self.graph("graph.json")
        (self.dir / "cert.json").write_bytes((self.place / "cert.json").read_bytes())


def targets(paths: dict[str, Path], names: list[str]) -> None:
    """What the audit says of these models. It asks for the roots with step properties and refinements as well. A name
    may also be a directory with the certificate of a proposer."""
    audits = Audits(paths)
    rows = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}
    places = {name: Path(name).resolve() for name in names if (Path(name) / "cert.json").is_file()}
    need(set(names) - set(places) <= set(rows), "not in targets.tsv")
    for name in names:
        if name in places:
            model: Any = Proposed(places[name], paths)
            record = model.attempt()
            need(record["outcome"] == "safe", f"{name}: {record['detail']}")
        else:
            model = proved(paths, rows[name])
        label = places[name].name if name in places else name
        print(f"{label}\t{json.dumps(audits.report(model, 'General', 'Proof', 'result'))}", flush=True)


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
