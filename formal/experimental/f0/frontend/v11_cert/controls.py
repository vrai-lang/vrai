"""Negative controls: every hint, slice and trace of this lane, broken in turn.

    python3 -B controls.py BUILD OUT LEAN DUMP SPOCK

OUT must not exist yet. Each control changes one thing in material that the same run accepts. A
`false` control passes only if the kernel proves that the check returns false. A `rejected`
control passes only if Lean refuses the file and gives the expected message.
"""
import copy
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import prove
from prove import HEADER, ROOT, engine, v11

FAST = prove.FAST
JOBS = prove.JOBS
BUILD, OUT, LEAN, DUMP, SPOCK = (Path(x).resolve() for x in sys.argv[1:6])
SAFE = ("spock/specs/tcommit.spock", "three_rms")
TRACE = ("spock/specs/stale_shrink.spock", "patient_too_short")
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
CONSTRAINED = HERE.parent / "v11/controls/constrained.spock"
STEPPED = HERE.parent / "v11/controls/stepped.spock"
STEPS = HERE.parent / "v11/controls/step_props.spock"
STARTS = HERE / "controls/starts.spock"
CAP = HERE / "controls/cap.spock"


def lean(cwd: Path, *args: str) -> tuple[int, str]:
    r = subprocess.run([LEAN, "-j1", "-M12000", "-s262144", *args], cwd=cwd, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
                       env=dict(os.environ, LEAN_PATH=f"{cwd}:{BUILD / 'lib'}"))
    return r.returncode, r.stdout


def module(cwd: Path, name: str, text: str) -> tuple[int, str]:
    (cwd / f"{name}.lean").write_text(text)
    code, said = lean(cwd, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean")
    (cwd / f"{name}.log").write_text(said)
    return code, said


def must(cwd: Path, name: str, text: str) -> None:
    code, said = module(cwd, name, text)
    if code:
        raise SystemExit(f"{name} must compile:\n{said[:2000]}")


def hint(cwd: Path, *args: str) -> str:
    (cwd / "Run.lean").write_text("import V11Hint\ndef main := F0.V11.Hint.main\n")
    code, said = lean(cwd, "--run", "Run.lean", *args)
    if code:
        raise SystemExit(said)
    return said


def claim(model: str, slots: str, outcome: str) -> str:
    return f'Claim graph "{model}" (.Full) [{slots}] (pendingOf graph "{model}") ({outcome})'


def own(name: str, source: Path) -> Path:
    """A directory with the graph of a control file that is not in the corpus."""
    cwd = OUT / name
    cwd.mkdir()
    at = source.relative_to(HERE.parent)
    (cwd / "graph.json").write_bytes(subprocess.check_output([DUMP, at], cwd=HERE.parent, timeout=90))
    return cwd


def tabled(cwd: Path, source: Path, model: str) -> dict[str, str]:
    """Write `<model>.json` and `<model>_slots.json`. Returns the printed lines."""
    for old in ("engine.json", "cert.json", "slots_.json"):
        (cwd / old).unlink(missing_ok=True)
    why = engine["states"](SPOCK, source, model, cwd)
    assert not why, why
    said = hint(cwd, "table", "graph.json", model, "engine.json")
    hint(cwd, "slots", "graph.json", model, "0", "0", "1")
    (cwd / "cert.json").rename(cwd / f"{model}.json")
    (cwd / "slots_.json").rename(cwd / f"{model}_slots.json")
    return dict(line.split("\t", 1) for line in said.splitlines())


def subject(model: str, scope: str) -> str:
    return f"""
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {v11["coverage"](scope)}
def program : Program := program% "graph.json" "{model}"
"""


def write(path: Path, value: object) -> None:
    path.write_text(json.dumps(value))


def checks(cwd: Path, name: str, header: str, rows: list[tuple[str, str, bool]]) -> list[tuple[str, str]]:
    """One file of theorems `check = value`, each by the kernel. All must hold."""
    text = f"import Data\n{header}"
    for i, (_, term, value) in enumerate(rows):
        text += f"theorem control{i} : ({term}) = {str(value).lower()} := kernel_rfl%\n"
    code, said = module(cwd, name, text)
    if code:
        raise SystemExit(f"{name}:\n{said[:3000]}")
    return [("accepted" if value else "false", label) for label, _, value in rows]


def setup(name: str, key: tuple[str, str], graphs: dict[str, bytes]) -> Path:
    cwd = OUT / name
    cwd.mkdir()
    (cwd / "graph.json").write_bytes(graphs[key[0]])
    return cwd


def safe(graphs: dict[str, bytes]) -> list[tuple[str, str]]:
    cwd = setup("safe", SAFE, graphs)
    why = engine["states"](SPOCK, ROOT / SAFE[0], SAFE[1], cwd)
    assert not why, why
    hint(cwd, "table", "graph.json", SAFE[1], "engine.json")
    hint(cwd, "slots", "graph.json", SAFE[1], "0", "0", "1")
    good = json.loads((cwd / "slots_.json").read_text())
    (cwd / "slots_.json").rename(cwd / "whole.json")
    hint(cwd, "slots", "graph.json", SAFE[1], "2", "0", "4")
    cert = json.loads((cwd / "cert.json").read_text())
    states, slots = cert["states"], good["slots"]
    at = max(range(len(slots)), key=lambda i: len(set(slots[i])))
    if len(set(slots[at])) < 2:
        raise ValueError("this model cannot tell slots apart")

    def slotted(name: str, edit: object) -> str:
        new = copy.deepcopy(good)
        edit(new["slots"])
        write(cwd / f"{name}.json", new)
        return f'cover program all all (slots% "{name}.json")'

    def stated(name: str, new: list[object]) -> str:
        write(cwd / f"{name}.json", {**cert, "states": new})
        return f'(tree% "{name}.json")'

    first, other = slots[at][0], next(n for n in slots[at] if n != slots[at][0])

    def swap(s: list[list[int]]) -> None:
        j = s[at].index(other)
        s[at][0], s[at][j] = s[at][j], s[at][0]
    # A state that is not initial, replaced by a copy of another one: the table lacks it.
    target = next(i for i, s in enumerate(states) if s != states[at] and first == seat(len(states), i))
    lacking = states[:target] + [states[at]] + states[target + 1:]
    tampered = states[:target] + [change(states[target])] + states[target + 1:]
    must(cwd, "Data", f"import V11Slice\n{prove.BASE}{FAST}{subject(SAFE[1], '-')}\n"
         'table "cert.json"\ndef all : Tree := tree% "cert.json"\n')
    whole = 'cover program all all (slots% "whole.json")'
    missing = stated("lacking", lacking)
    found = checks(cwd, "Slots", FAST, [
        ("the unchanged slots", whole, True),
        ("a slot that names another state", slotted("other", lambda s: s[at].__setitem__(0, other)), False),
        ("a slot past the table", slotted("past", lambda s: s[at].__setitem__(0, 10 ** 6)), False),
        ("slot zero", slotted("zero", lambda s: s[at].__setitem__(0, 0)), False),
        ("one slot missing", slotted("short", lambda s: s[at].pop()), False),
        ("one slot too many", slotted("long", lambda s: s[at].append(first)), False),
        ("no slots for a state", slotted("none", lambda s: s[at].clear()), False),
        ("two slots exchanged", slotted("swapped", swap), False),
        ("hints that end early", "cover program all all .leaf", False),
        ("hints for a state that the table does not hold",
         'cover program all .leaf (slots% "whole.json")', False),
        ("a table that lacks a reached state",
         f'cover program {missing} {missing} (slots% "whole.json")', False),
        ("no other slot of that table helps",
         f"(List.range 256).any fun n => match fetch {missing} n with "
         f'| some u => u.same (states% "cert.json" {target}) | none => false', False),
        ("a state changed in one field",
         f'cover program {stated("tampered", tampered)} {stated("tampered", tampered)} '
         '(slots% "whole.json")', False),
        ("the initial states at their slots", 'hits all program.starts (starts% "starts.json")', True),
        ("an initial state at another slot",
         f"hits all program.starts {[2 if n != 2 else 3 for n in json.loads((cwd / 'starts.json').read_text())]}",
         False),
        ("an initial state without a slot", "hits all program.starts []", False),
    ])
    for i, a in enumerate(("00", "01", "10", "11")):
        must(cwd, f"Slice{i}", f'import Data\n{FAST}\nslice "slots_{a}.json" "{a}"\n')
    every = "import Slice0\nimport Slice1\nimport Slice2\nimport Slice3\n"
    left = "theorem c_0 : Covered program t_ t_0 := Covered.node c_00 s_0 c_01\n"
    right = "theorem c_1 : Covered program t_ t_1 := Covered.node c_10 s_1 c_11\n"
    must(cwd, "Join", every + FAST + left + right +
         "theorem c_ : Covered program t_ t_ := Covered.node c_0 s_ c_1\n")
    found.append(("accepted", "four slices and the states between them"))
    joins = [
        ("a slice left out", "import Slice0\nimport Slice2\nimport Slice3\n", left, "Unknown identifier `c_01`"),
        ("a gap between slices", every, left + right +
         "theorem c_ : Covered program t_ t_ := Covered.node c_00 s_ c_1\n", "ype mismatch"),
        ("a slice used twice", every, left +
         "theorem c_ : Covered program t_ t_ := Covered.node c_0 s_ c_0\n", "ype mismatch"),
        ("slices in the wrong order", every, left + right +
         "theorem c_ : Covered program t_ t_ := Covered.node c_1 s_ c_0\n", "ype mismatch"),
        ("another state between two slices", every, left + right +
         "theorem c_ : Covered program t_ t_ := Covered.node c_0 s_0 c_1\n", "ype mismatch"),
        ("part of the table offered as the whole", every, left +
         "theorem c_ : Covered program t_ t_ := c_0\n", "ype mismatch"),
        ("the hints of another slice", "import Data\n", 'slice "slots_01.json" "00"\n', "(kernel)"),
        ("a slice without the state after it", "import Data\n", 'slice "cut.json" "00"\n',
         "a separator is missing"),
    ]
    cut = json.loads((cwd / "slots_00.json").read_text())
    write(cwd / "cut.json", {**cut, "after": None})
    return found + rejected(cwd, FAST, joins)


def rejected(cwd: Path, header: str, rows: list[tuple[str, str, str, str]]) -> list[tuple[str, str]]:
    def one(i: int) -> tuple[str, str]:
        label, imports, body, message = rows[i]
        code, said = module(cwd, f"Bad{i}", f"{imports}{header}\n{body}")
        if code == 0 or message not in said:
            raise SystemExit(f"{cwd.name}: {label}: wanted `{message}`, got:\n{said[:1500]}")
        return "rejected", label
    with ThreadPoolExecutor(limited(JOBS)) as pool:
        return list(pool.map(one, range(len(rows))))


def seat(count: int, index: int) -> int:
    """The slot of the state at this position in a table of this size."""
    low, bit = 0, 1
    while True:
        half = count // 2
        if index == half:
            return low + bit
        if index < half:
            count = half
        else:
            count, index, low = count - half - 1, index - half - 1, low + bit
        bit *= 2


def change(v: object) -> object:
    """Change the first integer, flag or constructor of a value that has one."""
    if isinstance(v, bool):
        return not v
    if isinstance(v, int):
        return v + 1
    if isinstance(v, dict) and not v["a"]:
        return {**v, "k": v["k"] + 1}
    parts = v["a"] if isinstance(v, dict) else v
    for i in reversed(range(len(parts))):
        new = change(parts[i])
        if new != parts[i]:
            parts = parts[:i] + [new] + parts[i + 1:]
            break
    return {**v, "a": parts} if isinstance(v, dict) else parts


def trace(graphs: dict[str, bytes]) -> list[tuple[str, str]]:
    cwd = setup("trace", TRACE, graphs)
    engine["report"](SPOCK, ROOT / TRACE[0], TRACE[1], cwd)
    hint(cwd, "trace", "graph.json", TRACE[1], "report.json")
    good = json.loads((cwd / "cert.json").read_text())  # last state first
    places = json.loads((cwd / "places.json").read_text())
    steps = len(good["states"]) - 1

    def told(name: str, edit: object) -> str:
        new = copy.deepcopy(good)
        edit(new["states"])
        write(cwd / f"{name}.json", new)
        return f'(trace% "{name}.json")'

    def bump(s: list[object]) -> None:
        s[4] = change(s[4])

    def exchange(s: list[object]) -> None:
        s[3], s[4] = s[4], s[3]
    must(cwd, "Data", f"import V11Span\nimport V11Cert\n{prove.BASE}{HEADER}{subject(TRACE[1], '-')}\n"
         'def trace : List V := trace% "cert.json"\n'
         'def failure : SourceSem.Failure := failure% "cert.json"\n'
         f"def places : List Nat := {places}\n"
         "/-- Does any place at all make every step hold? -/\n"
         "def possible (tr : List V) : Bool := (tr.zip tr.tail).all fun (w, v) =>\n"
         "  (List.range 64).any fun n => advances program v w n\n"
         "theorem bound : Bound graph model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
         "theorem low : Span program trace 0 4 := span (ns := places.take 4) kernel_rfl%\n"
         f"theorem high : Span program trace 5 {steps - 5} := span (ns := places.drop 5) kernel_rfl%\n"
         f"theorem all : Span program trace 0 {steps} := span (ns := places) kernel_rfl%\n"
         "theorem broken : Violation graph model scope trace failure :=\n"
         f"  replayed (n := {steps}) bound all kernel_rfl% kernel_rfl%\n")
    found = checks(cwd, "Traces", HEADER, [
        ("the engine's trace", "follows program trace places", True),
        ("its start and its failure", "ends program trace failure", True),
        ("a wrong place", "follows program trace (9 :: places.tail)", False),
        ("a place missing leaves a shorter span", f"Nat.beq (places.drop 1).length {steps}", False),
        ("a trace without its last state", f"ends program {told('headless', lambda s: s.pop(0))} failure", False),
        ("a trace without its first state", f"ends program {told('rootless', lambda s: s.pop())} failure", False),
        ("a trace without a middle state", f"possible {told('gapped', lambda s: s.pop(4))}", False),
        ("the same test on the engine's trace", "possible trace", True),
        ("a field changed in one state", f"possible {told('bumped', bump)}", False),
        ("two states exchanged", f"possible {told('exchanged', exchange)}", False),
        ("another failure", "ends program trace .deadlock", False),
        ("another invariant", "ends program trace (.predicateFalse 7)", False),
        ("an empty trace", "ends program [] failure", False),
        ("fewer steps than the trace has", f"Nat.beq trace.length ({steps - 1} + 1)", False),
    ])
    report = json.loads((cwd / "report.json").read_text())
    report["trace"][2]["state"].pop("now")
    write(cwd / "fieldless.json", report)
    code, said = lean(cwd, "--run", "Run.lean", "trace", "graph.json", TRACE[1], "fieldless.json")
    if code == 0:
        raise SystemExit(f"a report whose state lacks a field:\n{said}")
    found.append(("rejected", "a report whose state lacks a field"))
    head = f"theorem result : {claim(TRACE[1], '', '.violation trace failure')} :=\n  "
    proof = "claim (coverage := scope) kernel_rfl% (violationC_of_violation broken)\n"
    must(cwd, "Claimed", f"import Data\n{HEADER}{head}{proof}")
    found.append(("accepted", "the claim"))
    return found + rejected(cwd, HEADER, [
        ("spans with a gap", "import Data\n", f"theorem whole : Span program trace 0 {steps} :=\n"
         f"  Span.join (n := 4) (k := {steps - 4}) low high\n", "ype mismatch"),
        ("a span offered as the whole trace", "import Data\n",
         "theorem r : Violation graph model scope trace failure :=\n"
         "  replayed (n := 4) bound low kernel_rfl% kernel_rfl%\n", "(kernel)"),
        ("a span claimed longer than its places", "import Data\n",
         f"theorem whole : Span program trace 0 {steps} := span (ns := places.take 4) kernel_rfl%\n",
         "ype mismatch"),
        ("a trace offered as safety", "import Data\n",
         f"theorem result : {claim(TRACE[1], '', '.safe')} :=\n  {proof}", "ype mismatch"),
        ("a claim of another failure", "import Data\n",
         f"theorem result : {claim(TRACE[1], '', '.violation trace .deadlock')} :=\n  {proof}",
         "ype mismatch"),
        ("a claim with a constraint that the source lacks", "import Data\n",
         f"theorem result : {claim(TRACE[1], '("constraints", 3)', '.violation trace failure')} :=\n"
         f"  {proof}", "(kernel)"),
    ])


def constrained(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """Constraints hide nothing: slot 0 is a claim that the kernel checks."""
    cwd = own("constrained", CONSTRAINED)
    lines = tabled(cwd, CONSTRAINED, "cut_off")
    name, at = lines["constraints"].split("@")
    good = json.loads((cwd / "cut_off_slots.json").read_text())
    slots = good["slots"]
    out = next(i for i, s in enumerate(slots) if s == [0])  # its only successor is excluded
    kept = next(i for i, s in enumerate(slots) if 0 not in s)

    def slotted(name: str, i: int, new: list[int]) -> str:
        edited = copy.deepcopy(good)
        edited["slots"][i] = new
        write(cwd / f"{name}.json", edited)
        return f'cover cutOff all all (slots% "{name}.json")'
    must(cwd, "Data", f"import V11Slice\n{prove.BASE}{HEADER}open F0.V11.FastC F0.V11.Fast\n"
         'def graph : Surface.Graph := inputGraph% "graph.json"\n' + "".join(
             f'def {n} : Context := ⟨program% "graph.json" "{m}", filters% "graph.json" "{m}"⟩\n'
             for n, m in (("cutOff", "cut_off"), ("hiddenStart", "hidden_start"),
                          ("hiddenSuccessor", "hidden_successor"), ("unsatisfiable", "unsatisfiable"),
                          ("masked", "masked_deadlock"))) + """
def all : Tree := tree% "cut_off.json"
def at' (n : Int) : V := .con 0 [.int n]
def only (n : Int) : Tree := .node .leaf (at' n) .leaf
def excludes (c : Context) (v : V) : Bool :=
  match c.base.admits c.filters v with | .ok false => true | _ => false
/-- The same model without its invariants. There, slot 0 would pass. -/
def lax : Context := { hiddenSuccessor with base := { hiddenSuccessor.base with invariants := [] } }
/-- The same model with a constraint list that admits everything. -/
def open' : Context := { cutOff with constraints := [] }
theorem bound : BoundC graph "cut_off" .full cutOff := ⟨kernel_rfl%, kernel_rfl%⟩
theorem first : FastC.starts cutOff all (starts% "starts.json") = true := kernel_rfl%
theorem body : FastC.Covered cutOff all all := covered (s := slots% "cut_off_slots.json") kernel_rfl%
theorem proof : SafeC graph "cut_off" .full := FastC.safe bound first body
""")
    header = HEADER + "open F0.V11.FastC F0.V11.Fast\n"
    bad = ".node .leaf [0] .leaf"
    found = checks(cwd, "Slots", header, [
        ("the unchanged slots, one of them 0", 'cover cutOff all all (slots% "cut_off_slots.json")', True),
        ("slot 0 for an admitted state", slotted("admitted", kept, [0]), False),
        ("a slot of the table for an excluded state", slotted("inside", out, [1]), False),
        ("a slot past the table for an excluded state", slotted("past", out, [10 ** 6]), False),
        ("no slot for an excluded state", slotted("silent", out, []), False),
        ("the constraint excludes the bad successor", "excludes hiddenSuccessor (at' 9)", True),
        ("slot 0 for an excluded successor that breaks an invariant",
         f"cover hiddenSuccessor (only 0) (only 0) ({bad})", False),
        ("the same slot without the invariant", f"cover lax (only 0) (only 0) ({bad})", True),
        ("the constraint excludes the bad start", "excludes hiddenStart (at' 9)", True),
        ("slot 0 for an excluded start that breaks an invariant",
         "FastC.starts hiddenStart all [2, 0] || FastC.starts hiddenStart all [1, 0] || "
         "FastC.starts hiddenStart all [3, 0]", False),
        ("no start that the constraints admit", "FastC.starts unsatisfiable all [0]", False),
        ("that start is outside, so only the count fails",
         "lands unsatisfiable all none unsatisfiable.base.starts [0]", True),
        ("no constraint at all", 'FastC.starts open\' all (starts% "starts.json")', False),
        ("an excluded state in the table", f"cover cutOff (only 3) (only 3) ({bad})", False),
        ("a deadlock at the edge of the constraint",
         "cover masked (only 2) (only 2) (.node .leaf [] .leaf)", False),
    ])
    good_claim = f"  claim (coverage := .full) kernel_rfl% proof\n"
    must(cwd, "Claimed", f"import Data\n{HEADER}theorem result : "
         f"{claim('cut_off', f'(\"{name}\", {at})', '.safe')} :=\n{good_claim}")
    found.append(("accepted", "the claim, which names the constraint"))

    def claimed(label: str, slots: str) -> tuple[str, str, str, str]:
        return (label, "import Data\n", f"theorem result : {claim('cut_off', slots, '.safe')} :=\n{good_claim}",
                "(kernel)")
    return found + rejected(cwd, header, [
        claimed("a claim with the constraints at another slot", f'("{name}", {int(at) + 1})'),
        claimed("a claim that leaves the constraints out", ""),
        claimed("a claim that names the constraints otherwise", f'("invariants", {at})'),
        claimed("a claim that names the constraints twice", f'("{name}", {at}), ("{name}", {at})'),
        ("a witness without the invariants that `outside` checks", "import Data\n",
         'theorem b : BoundC graph "hidden_successor" .full lax := ⟨kernel_rfl%, kernel_rfl%⟩\n', "(kernel)"),
        ("a witness without the constraints", "import Data\n",
         "theorem b : BoundC graph \"cut_off\" .full open' := ⟨kernel_rfl%, kernel_rfl%⟩\n", "(kernel)"),
        ("a witness for another model", "import Data\n",
         'theorem b : BoundC graph "cut_off" .full masked := ⟨kernel_rfl%, kernel_rfl%⟩\n', "(kernel)"),
        ("safety within constraints offered as plain safety", "import Data\n",
         'theorem s : Safe graph "cut_off" .full := proof\n', "ype mismatch"),
    ])


def stepped(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """A step constraint judges a pair, so each slot is checked from its own source.

    The reader still refuses `step_constraints`. These contexts come from the loader, which puts the
    predicates of `stepped.spock` in force, and no control here states a claim about the source.
    """
    cwd = own("stepped", STEPPED)
    must(cwd, "Data", f"""import V11Slice
import V11Span
{prove.BASE}{HEADER}open F0.V11.FastC F0.V11.Fast
open Lean Elab Term in
/-- A model with these step constraints in force. -/
elab "under% " model:str names:str* : term => do
  let .ok (plan, _) := prepare (← graphFile "graph.json") model.getString | throwError "plan"
  let sources : List Filter := names.toList.zipIdx.map fun (n, i) => ⟨.step, i, n.getString⟩
  let .ok (p, is) := loadWith plan model.getString (sources.map fun f => (f.kind, f.name))
    | throwError "load"
  let some ks := attach sources is | throwError "attach"
  return toExpr (⟨p, ks⟩ : F0.V11.Context)
def rises : Context := under% "fan" "rises"
def notFromTwo : Context := under% "fan" "not_from_two"
def faulting : Context := under% "fan" "faults_from_three"
def neverFour : Context := under% "fan_bad" "never_four"
def at' (n : Int) : V := .con 0 [.int n]
/-- 0 at slot 4, 1 at slot 2, 2 at slot 1, 3 at slot 5 and 4 at slot 3. -/
def five : Tree := .node (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) (at' 2)
  (.node (.node .leaf (at' 3) .leaf) (at' 4) .leaf)
/-- Slots of this shape: those of 0, 1, 2, 3 and 4. -/
def told (a b c d e : List Nat) : Slots := .node (.node (.node .leaf a .leaf) b .leaf) c
  (.node (.node .leaf d .leaf) e .leaf)
/-- What the source says of 4 from this state. -/
def judged (c : Context) (x : Int) (r : SourceSem.Res Bool) : Bool := c.lets (some (at' x)) (at' 4) == r
theorem safe_ : notFromTwo.Safe := FastC.closed (all := five) (ns := [4]) kernel_rfl%
  (covered (s := told [2, 1, 5] [3] [0] [3] [3]) kernel_rfl%)
""")
    header = HEADER + "open F0.V11.FastC F0.V11.Fast\n"
    return [("accepted", "a model safe within a step constraint")] + checks(cwd, "Slots", header, [
        ("the slots of a constraint that admits every step", "cover rises five five (told [2, 1, 5] [3] [3] [3] [3])", True),
        ("slot 0 on an admitted pair", "cover rises five five (told [2, 1, 5] [0] [3] [3] [3])", False),
        ("the constraint stops 2 to 4 alone", "judged notFromTwo 2 (.ok false) && (judged notFromTwo 1 (.ok true) && "
         "judged notFromTwo 3 (.ok true))", True),
        ("slot 0 for that step", "step notFromTwo five (at' 2) [0]", True),
        ("the place of 4 for the step from 2, which is stopped", "step notFromTwo five (at' 2) [3]", False),
        ("the stopped step judged from another source", "step notFromTwo five (at' 1) [0]", False),
        ("the place of another state", "step notFromTwo five (at' 1) [1]", False),
        ("the constraint faults from 3 to 4 alone", "judged faulting 3 .fault && judged faulting 1 (.ok true)", True),
        ("the place of 4 for a step on which the constraint faults", "step faulting five (at' 3) [3]", False),
        ("slot 0 for a step on which the constraint faults", "step faulting five (at' 3) [0]", False),
        ("the place of 4 from a source without the fault", "step faulting five (at' 1) [3]", True),
        ("slot 0 for a stopped step to a state that breaks an invariant",
         "judged neverFour 1 (.ok false) && step neverFour five (at' 1) [0]", False),
        ("a trace that breaks the invariant of the raw model",
         "ends neverFour.base [at' 4, at' 1, at' 0] (.predicateFalse 0) && "
         "follows neverFour.base [at' 4, at' 1, at' 0] [0, 0]", True),
        ("the same trace under the constraint, which stops its last step",
         "neverFour.passes [at' 4, at' 1, at' 0]", False),
        ("a trace on which the constraint faults", "faulting.passes [at' 4, at' 3, at' 0]", False),
        ("a trace around that step", "faulting.passes [at' 4, at' 1, at' 0]", True),
    ])


def steady(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """Step properties beside a closure: the table covers the model, and each state keeps its steps.

    0 steps to 1, 2 and 3, those step to 4, and 4 steps to itself. So a property can fail from one state
    of the table and hold from all others.
    """
    cwd = own("steady", STEPS)
    models = dict(climbs="climbs", shared="shared", faulting="faulting", still_="still", empty_="empty",
                  outside="outside", held_="outside_holds")
    must(cwd, "Data", "import V11StepFast\nimport StepStatementV11\n" + prove.BASE + HEADER + """
open F0.V11.FastC F0.V11.Fast
def graph : Surface.Graph := inputGraph% "graph.json"
""" + "".join(f'def {name} : StepContext := steps% "graph.json" "{model}"\n' for name, model in models.items()) + """
def at' (n : Int) : V := .con 0 [.int n]
/-- 2 at slot 1, 1 at slot 2, 4 at slot 3, 0 at slot 4 and 3 at slot 5. -/
def five : Tree := .node (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) (at' 2)
  (.node (.node .leaf (at' 3) .leaf) (at' 4) .leaf)
/-- The states that the constraint x < 4 admits. 3 is at slot 3. -/
def inner : Tree := .node (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) (at' 2) (.node .leaf (at' 3) .leaf)
def places : Slots := .node (.node (.node .leaf [2, 1, 5] .leaf) [3] .leaf) [3]
  (.node (.node .leaf [3] .leaf) [3] .leaf)
/-- 0 for the step to 4, which the constraint excludes. -/
def stops : Slots := .node (.node (.node .leaf [2, 1, 3] .leaf) [0] .leaf) [0] (.node .leaf [0] .leaf)
def tr (xs : List Int) : List V := xs.map at'
/-- What the state semantics leaves out. A claim that covers the properties still counts them here. -/
def over : F0.Canonical.Coverage := .projected [("step_properties", 3)] []
theorem bound : BoundS graph "climbs" over climbs := ⟨kernel_rfl%, kernel_rfl%⟩
theorem starts_ : Fast.hits five climbs.context.base.starts [4] = true := kernel_rfl%
theorem body : Fast.Covered climbs.context.base five five := Fast.covered (s := places) kernel_rfl%
theorem steps_ : Held climbs five := (kernel_rfl% : five.every climbs.heldAt = true)
theorem proof : SafeS graph "climbs" over := Fast.safeS bound rfl starts_ body steps_
theorem again : SafeS graph "climbs" over := Tree.safeS bound rfl kernel_rfl%
  (kernel_rfl% : Tree.every (good climbs.context.base five) five = true) steps_
theorem boundHeld : BoundS graph "outside_holds" over held_ := ⟨kernel_rfl%, kernel_rfl%⟩
theorem startsHeld : FastC.starts held_.context inner [4] = true := kernel_rfl%
theorem bodyHeld : FastC.Covered held_.context inner inner := FastC.covered (s := stops) kernel_rfl%
theorem stepsHeld : Held held_ inner := (kernel_rfl% : inner.every held_.heldAt = true)
theorem proofHeld : SafeS graph "outside_holds" over := FastC.safeS boundHeld startsHeld bodyHeld stepsHeld
theorem againHeld : SafeS graph "outside_holds" over := Tree.safeSC boundHeld kernel_rfl%
  (kernel_rfl% : Tree.every (goodC held_.context inner) inner = true) stepsHeld
theorem boundShared : BoundS graph "shared" over shared := ⟨kernel_rfl%, kernel_rfl%⟩
theorem broken : ViolationS graph "shared" over (tr [4, 2, 0]) (.stepPropertyFalse 0) :=
  violationS boundShared kernel_rfl%
""")
    # Comparing Held propositions in the elaborator can unfold the entire
    # transition table. As in kernel_rfl%, let the kernel check the argument.
    kernel_steps = """
open Lean Elab Term in
elab "kernel_steps% " h:term : term <= t => do
  return mkApp2 (mkConst ``id [0]) (← instantiateMVars t) (← elabTerm h none)
"""
    header = HEADER + "open F0.V11.FastC F0.V11.Fast\n"
    found = [("accepted", label) for label in (
        "safe steps beside a closure by slot", "the same beside a search tree",
        "safe steps within a constraint, by slot", "the same beside a search tree within a constraint",
        "a step that breaks a property")] + checks(cwd, "Steps", header, [
        ("every state of the table keeps its steps", "five.every climbs.heldAt", True),
        ("a property that fails from one state", "five.every shared.heldAt", False),
        ("that state", "shared.heldAt (at' 2)", False),
        ("the state next to it", "shared.heldAt (at' 1)", True),
        ("a property that faults from one state", "faulting.heldAt (at' 3)", False),
        ("properties that only a step from 4 to itself would break", "five.every still_.heldAt", True),
        ("an empty setting", "five.every empty_.heldAt", True),
        ("a step to a state that the constraint excludes", "outside.heldAt (at' 1)", False),
        ("a step that fails at the end of a trace", "brokenS shared (tr [4, 2, 0]) (.stepPropertyFalse 0)", True),
        ("the step to the same state from another one", "brokenS shared (tr [4, 1, 0]) (.stepPropertyFalse 0)", False),
        ("the trace without its last state", "brokenS shared (tr [2, 0]) (.stepPropertyFalse 0)", False),
        ("the trace without its first state", "brokenS shared (tr [4, 2]) (.stepPropertyFalse 0)", False),
        ("the trace without its middle", "brokenS shared (tr [4, 0]) (.stepPropertyFalse 0)", False),
        ("a trace that goes on past the failure", "brokenS shared (tr [4, 4, 2, 0]) (.stepPropertyFalse 0)", False),
        ("another slot", "brokenS shared (tr [4, 2, 0]) (.stepPropertyFalse 1)", False),
        ("a fault in place of a false property", "brokenS shared (tr [4, 2, 0]) (.stepPropertyFault 0)", False),
        ("a step on which a property faults", "brokenS faulting (tr [4, 3, 0]) (.stepPropertyFault 0)", True),
        ("the same called false", "brokenS faulting (tr [4, 3, 0]) (.stepPropertyFalse 0)", False),
        ("a failing step out of the constraint", "brokenS outside (tr [4, 1, 0]) (.stepPropertyFalse 0)", True),
    ])

    def stated(model: str, setting: str, constraints: str = "", out: str = ".safe") -> str:
        return (f'theorem result : StepStatementV11.Claim graph "{model}" .Full [{constraints}] {setting} '
                f'(pendingOf graph "{model}") ({out}) :=\n  StepStatementV11.claim (coverage := over) kernel_rfl% ')
    rises, limit = '(some ⟨3, ["rises"]⟩)', '("constraints", 4)'
    fails = ".stepViolation (tr [4, 2, 0]) (.stepPropertyFalse 0)"
    for name, text in [("Safe", stated("climbs", rises) + "proof"),
                       ("Held", stated("outside_holds", rises, limit) + "proofHeld"),
                       ("Fails", stated("shared", '(some ⟨3, ["not_from_two"]⟩)', out=fails) + "broken")]:
        must(cwd, f"Claimed{name}", f"import Data\n{HEADER}{text}\n")
        found.append(("accepted", f"the claim, {name.lower()}"))
    # The slices of a table. `climbs` has this very table, and `shared` a property that fails in it.
    tabled(cwd, STEPS, "climbs")
    slices = "import Data\n", 'table "climbs.json"\ndef stepped : StepContext := {}\nheldslice ""\n'
    # Submit the bad final argument directly to the kernel. Trying to unify
    # the two reductions of Held during elaboration can exhaust recursion first.
    supply = """open Lean Elab Term in
elab "supply% " f:term:max x:term:max : term => do
  return mkApp (← elabTerm f none) (← elabTerm x none)
"""
    must(cwd, "Slices", slices[0] + header + kernel_steps + supply + slices[1].format("climbs") +
         "example : Held climbs t_ := h_\n"
         'example : SafeS graph "climbs" over := Fast.safeS bound rfl starts_ body (kernel_steps% steps_)\n'
         'example : SafeS graph "climbs" over := supply% (Fast.safeS bound rfl starts_ body) steps_\n')
    found.append(("accepted", "the steps of a table"))
    imports = "import Data\n"
    return found + rejected(cwd, header, [
        ("the steps of a table with a failing one", imports, slices[1].format("shared"), "(kernel)"),
        ("a failing check offered as a proof", imports,
         "theorem h : Held shared five := (kernel_rfl% : five.every shared.heldAt = true)\n", "(kernel)"),
        ("the steps of another model", imports, kernel_steps +
         'theorem r : SafeS graph "shared" over := Fast.safeS boundShared rfl starts_ body (kernel_steps% steps_)\n',
         "(kernel) application type mismatch"),
        ("the steps of a part of the table", imports, kernel_steps +
         "theorem h : Held shared (.node .leaf (at' 1) .leaf) :=\n"
         "  (kernel_rfl% : (Tree.node .leaf (at' 1) .leaf).every shared.heldAt = true)\n"
         'theorem r : SafeS graph "shared" over := Fast.safeS boundShared rfl starts_ body (kernel_steps% h)\n',
         "(kernel) application type mismatch"),

        ("supplying the steps of another model directly", imports, supply +
         'theorem r : SafeS graph "shared" over := supply% (Fast.safeS boundShared rfl starts_ body) steps_\n',
         "(kernel) application type mismatch"),
        ("supplying a partial step table directly", imports, supply +
         "theorem h : Held shared (.node .leaf (at' 1) .leaf) :=\n"
         "  (kernel_rfl% : (Tree.node .leaf (at' 1) .leaf).every shared.heldAt = true)\n"
         'theorem r : SafeS graph "shared" over := supply% (Fast.safeS boundShared rfl starts_ body) h\n',
         "(kernel) application type mismatch"),
        ("a table that lacks a reached state", imports,
         "theorem r : Fast.Covered climbs.context.base inner inner := Fast.covered (s := stops) kernel_rfl%\n", "(kernel)"),
        ("safe states offered as safe steps", imports,
         'theorem r : SafeS graph "climbs" over :=\n'
         "  safeC_of_safe (Fast.safe (bound_of_boundS bound rfl) starts_ body)\n", "ype mismatch"),
        ("the properties of another model", imports,
         'theorem b : BoundS graph "shared" over climbs := ⟨kernel_rfl%, kernel_rfl%⟩\n', "(kernel)"),
        ("a constrained model read without its constraint", imports,
         'theorem r (h : Fast.hits inner held_.context.base.starts [4] = true)\n'
         "    (b : Fast.Covered held_.context.base inner inner) :\n"
         '    SafeS graph "outside_holds" over := Fast.safeS boundHeld rfl h b stepsHeld\n', "ype mismatch"),
        ("a trace that fails offered for another slot", imports,
         'theorem r : ViolationS graph "shared" over (tr [4, 2, 0]) (.stepPropertyFalse 1) := broken\n', "ype mismatch"),
        ("a claim that names no step properties", imports, stated("climbs", "none") + "proof\n", "(kernel)"),
        ("a claim that names another function", imports,
         stated("climbs", '(some ⟨3, ["falls"]⟩)') + "proof\n", "(kernel)"),
        ("a claim that leaves the last function out", imports, stated("climbs", "(some ⟨3, []⟩)") + "proof\n", "(kernel)"),
        ("a claim with the setting at another position", imports,
         stated("climbs", '(some ⟨4, ["rises"]⟩)') + "proof\n", "(kernel)"),
        ("a claim that leaves the constraint out", imports, stated("outside_holds", rises) + "proofHeld\n", "(kernel)"),
        ("a claim of the older statement without the omission", imports,
         'theorem r : Claim graph "climbs" .Full [] (pendingOf graph "climbs") .safe :=\n'
         "  claim (coverage := over) kernel_rfl% (safeC_of_safeS proof)\n", "(kernel)"),
    ])


def replays(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """A counterexample under constraints is one that they let through whole."""
    cwd = own("replays", CONSTRAINED)
    engine["report"](SPOCK, CONSTRAINED, "masked_deadlock", cwd)
    told = hint(cwd, "trace", "graph.json", "masked_deadlock", "report.json")
    lines = dict(line.split("\t", 1) for line in told.splitlines())
    name, at = lines["constraints"].split("@")
    places = json.loads((cwd / "places.json").read_text())
    n = len(places)
    must(cwd, "Data", f"""import V11Span
import V11Cert
{prove.BASE}{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def masked : Context := ⟨program% "graph.json" "masked_deadlock", filters% "graph.json" "masked_deadlock"⟩
def hidden : Context := ⟨program% "graph.json" "hidden_start", filters% "graph.json" "hidden_start"⟩
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
def nine : List V := [.con 0 [.int 9]]
theorem bound : BoundC graph "masked_deadlock" .full masked := ⟨kernel_rfl%, kernel_rfl%⟩
theorem hiddenBound : BoundC graph "hidden_start" .full hidden := ⟨kernel_rfl%, kernel_rfl%⟩
theorem steps : Span masked.base trace 0 {n} := span (ns := {places}) kernel_rfl%
theorem broken : ViolationC graph "masked_deadlock" .full trace failure :=
  replayedC (n := {n}) bound steps kernel_rfl% kernel_rfl% kernel_rfl%
theorem result : {claim("masked_deadlock", f'("{name}", {at})', ".violation trace failure")} :=
  claim (coverage := .full) kernel_rfl% broken
""")
    imports = "import Data\n"
    return [("accepted", "a trace that the constraints let through")] + checks(cwd, "Kept", HEADER, [
        ("a start that breaks an invariant of the raw model", "ends hidden.base nine (.predicateFalse 0)", True),
        ("that start, which the constraint excludes", "hidden.passes nine", False),
        ("an empty trace under constraints", "hidden.passes []", False),
    ]) + rejected(cwd, HEADER, [
        ("a trace from an excluded start", imports,
         'theorem r : ViolationC graph "hidden_start" .full nine (.predicateFalse 0) :=\n'
         "  replayedC (n := 0) hiddenBound Span.none kernel_rfl% kernel_rfl% kernel_rfl%\n", "(kernel)"),
        ("a constrained trace offered as a plain violation", imports,
         'theorem r : Violation graph "masked_deadlock" .full trace failure := broken\n', "ype mismatch"),
        ("a claim of the trace that leaves the constraint out", imports,
         f'theorem r : {claim("masked_deadlock", "", ".violation trace failure")} :=\n'
         "  claim (coverage := .full) kernel_rfl% broken\n", "(kernel)"),
    ])


def starts(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """Loading in pieces, and a trace without a step."""
    cwd = own("starts", STARTS)
    lines = hint(cwd, "pieces", "graph.json", "spread", "4").splitlines()
    cuts = [tuple(map(int, x.split("\t")[1:])) for x in lines]
    assert sum(n for _, n, _, _ in cuts) == 4 and sum(k for *_, k in cuts) == 3, cuts
    engine["report"](SPOCK, STARTS, "at_once", cwd)
    told = hint(cwd, "trace", "graph.json", "at_once", "report.json")
    assert "trace\t1\t" in told, told
    at = 'graph.json" "spread"'
    header = HEADER + "open F0.V11.Loads\n"
    must(cwd, "Data", f"""import V11Load
import V11Span
{prove.BASE}{header}
def graph : Surface.Graph := inputGraph% "graph.json"
def program : Program := program% "{at}
def raw : List V := raw% "{at}
def choice : Choice := choice% "{at}
def lax : Program := {{ program with invariants := [] }}
def cut : Choice := {{ choice with values := choice.values.take 3 }}
theorem at_ : focus program.prog budget [] [] (.call (initPlace% "{at}) []) = some choice := kernel_rfl%
theorem around : Around graph "spread" program (initPlace% "{at}) := fun _ => kernel_rfl%
theorem p0 : Piece program.prog choice raw 0 2 0 1 := piece kernel_rfl%
theorem p1 : Piece program.prog choice raw 2 1 1 1 := piece kernel_rfl%
theorem p2 : Piece program.prog choice raw 3 1 2 1 := piece kernel_rfl%
theorem j1 : Piece program.prog choice raw 0 3 0 2 := Piece.join (n := 2) (k := 1) p0 p1
theorem j2 : Piece program.prog choice raw 0 4 0 3 := Piece.join (n := 3) (k := 2) j1 p2
theorem bound : Bound graph "spread" .full program :=
  Loads.bound (raw := raw) around (ran at_ j2 kernel_rfl% kernel_rfl%) kernel_rfl% kernel_rfl% kernel_rfl%
def once : Program := program% "graph.json" "at_once"
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
theorem failing : Violation graph "at_once" .full trace failure :=
  replayed (n := 0) (p := once) ⟨kernel_rfl%, kernel_rfl%⟩ Span.none kernel_rfl% kernel_rfl%
theorem result : {claim("at_once", "", ".violation trace failure")} :=
  claim (coverage := .full) kernel_rfl% (violationC_of_violation failing)
""")
    found = [("accepted", "initial states in three pieces"), ("accepted", "a violation without a step")]
    imports = "import Data\n"
    return found + rejected(cwd, header, [
        ("a piece that says it gives no state", imports,
         "theorem p : Piece program.prog choice raw 2 1 1 0 := piece kernel_rfl%\n", "(kernel)"),
        ("a piece that puts its state elsewhere", imports,
         "theorem p : Piece program.prog choice raw 2 1 0 1 := piece kernel_rfl%\n", "(kernel)"),
        ("a guarded choice claimed to give a state", imports,
         "theorem p : Piece program.prog choice raw 1 1 1 1 := piece kernel_rfl%\n", "(kernel)"),
        ("pieces with a gap", imports,
         "theorem p : Piece program.prog choice raw 0 3 0 2 := Piece.join (n := 2) (k := 1) p0 p2\n",
         "ype mismatch"),
        ("pieces that leave out the last choice", imports,
         "theorem r : initial program.prog 0 = .done raw false := ran at_ j1 kernel_rfl% kernel_rfl%\n",
         "(kernel)"),
        ("a choice with fewer values", imports,
         f"theorem c : focus program.prog budget [] [] (.call (initPlace% \"{at}) []) = some cut :=\n"
         "  kernel_rfl%\n", "(kernel)"),
        ("a program without its invariants", imports,
         f"theorem a : Around graph \"spread\" lax (initPlace% \"{at}) := fun _ => kernel_rfl%\n", "(kernel)"),
        ("another action in place of `init`", imports,
         f"theorem a : Around graph \"spread\" program ((initPlace% \"{at}) + 1) := fun _ => kernel_rfl%\n",
         "(kernel)"),
        ("a start that does not fail", imports,
         "theorem v : Violation graph \"spread\" .full [raw.head!] (.predicateFalse 0) :=\n"
         "  replayed (n := 0) bound Span.none kernel_rfl% kernel_rfl%\n", "(kernel)"),
    ])


def around(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """`readC` apart from its run of `init`. The context at hand has no starts of its own."""
    cwd = own("around", CONSTRAINED)
    header = HEADER + "open F0.V11.Loads\n"
    at = 'graph.json" "cut_off"'
    place, asked = f'(initPlace% "{at})', f'(asked% "{at})'

    def says(name: str, stub: str, model: str = "cut_off", i: str = place, fs: str = asked) -> str:
        return (f'theorem {name} : AroundC graph "{model}" {stub} {i} :=\n'
                f"  aroundC {fs} kernel_rfl% fun _ => kernel_rfl%\n")
    must(cwd, "Data", f"""import V11Load
{prove.BASE}{header}
def graph : Surface.Graph := inputGraph% "graph.json"
/-- The start is a placeholder that no run of `init` gives. -/
def bare (c : Context) : Context := {{ c with base := {{ c.base with starts := [.int 7] }} }}
def stub : Context := bare ⟨program% "{at}, filters% "{at}⟩
def lax : Context := {{ stub with base := {{ stub.base with invariants := [] }} }}
def unheld : Context := {{ stub with constraints := [] }}
def moved : Context :=
  {{ stub with constraints := stub.constraints.map fun k =>
    {{ k with source := {{ k.source with position := k.source.position + 1 }} }} }}
def renamed : Context :=
  {{ stub with constraints := stub.constraints.map fun k => {{ k with source := {{ k.source with kind := .step }} }} }}
def raw : List V := raw% "{at}
{says("around", "stub")}theorem ran : initial stub.base.prog {place} = .done raw false := kernel_rfl%
theorem bound : BoundC graph "cut_off" .full (startAt stub raw) := boundC around ran nofun kernel_rfl%
/-- No run is evaluated here: `states` could be those of any run that goes through. -/
theorem any_run (states : List V) (r : initial stub.base.prog {place} = .done states false)
    (h : states ≠ []) : BoundC graph "cut_off" .full (startAt stub states) :=
  boundC around r h kernel_rfl%
""")
    imports = "import Data\n"
    # A model without constraints loads through `readC` as well.
    free = own("around_free", STARTS)
    spread = 'graph.json" "spread"'
    must(free, "Data", f"""import V11Load
{prove.BASE}{header}
def graph : Surface.Graph := inputGraph% "graph.json"
def program : Program := program% "{spread}
def stub : Context := ⟨{{ program with starts := [] }}, []⟩
def raw : List V := raw% "{spread}
theorem around : AroundC graph "spread" stub (initPlace% "{spread}) :=
  aroundC (asked% "{spread}) kernel_rfl% fun _ => kernel_rfl%
theorem bound : BoundC graph "spread" .full (startAt stub raw) := boundC around kernel_rfl% nofun kernel_rfl%
""")
    return [("accepted", "a constrained load around any run of `init`"),
            ("accepted", "the same for a model without constraints")] + rejected(cwd, header, [
        ("a context without its invariants", imports, says("a", "lax"), "(kernel)"),
        ("a context without its constraints", imports, says("a", "unheld"), "(kernel)"),
        ("a context without its constraints that asks for none", imports, says("a", "unheld", fs="[]"), "(kernel)"),
        ("constraints at another setting", imports, says("a", "moved"), "(kernel)"),
        ("a state constraint offered as a step constraint", imports, says("a", "renamed"), "(kernel)"),
        ("the context of another model", imports, says("a", "stub", model="masked_deadlock"), "(kernel)"),
        ("another action in place of `init`", imports, says("a", "stub", i=f"({place} + 1)"), "(kernel)"),
        ("a run that gives other states", imports,
         f"theorem r : initial stub.base.prog {place} = .done (_root_.raw ++ _root_.raw) false := kernel_rfl%\n", "(kernel)"),
        ("the placeholder offered as the real start", imports,
         'theorem b : BoundC graph "cut_off" .full stub := bound\n', "ype mismatch"),
        ("another scope", imports, 'theorem b : BoundC graph "cut_off" (.projected [("fairness", 1)] []) '
         "(startAt stub raw) :=\n  boundC around ran nofun kernel_rfl%\n", "(kernel)"),
        ("a run without states", imports,
         f"theorem b (r : initial stub.base.prog {place} = .done [] false) : "
         'BoundC graph "cut_off" .full (startAt stub []) :=\n  boundC around r (by decide) kernel_rfl%\n', "false"),
    ])


def cap(_: dict[str, bytes]) -> list[tuple[str, str]]:
    """The cap is exact: 2,000 states are proved, and for 2,001 there is not even a table."""
    assert prove.CAP == 2000
    cwd = own("cap", CAP)
    found = []
    for model, checks_ in (("at_cap", 'cover subject.base all all slots && hits all subject.base.starts first'),
                           ("held_at_cap", "FastC.cover subject all all slots && FastC.starts subject all first")):
        lines = tabled(cwd, CAP, model)
        assert lines["table"].split("\t")[0] == "2000", lines
        source = f'"graph.json" "{model}"'
        must(cwd, f"Closed_{model}", f"""import V11Slice
{prove.BASE}{FAST}
def subject : Context := ⟨program% {source}, filters% {source}⟩
def all : Tree := tree% "{model}.json"
def slots : Slots := slots% "{model}_slots.json"
def first : List Nat := starts% "starts.json"
theorem closed_ : ({checks_}) = true := kernel_rfl%
""")
        found.append(("accepted", f"{model}, a closure of 2000 states"))
    # The same states, and a property of every step between them.
    must(cwd, "Steady", f"""import V11StepFast
{prove.BASE}{HEADER}
def subject : StepContext := steps% "graph.json" "steady_at_cap"
def all : Tree := tree% "at_cap.json"
theorem steady : Held subject all := (kernel_rfl% : all.every subject.heldAt = true)
""")
    found.append(("accepted", "steady_at_cap, the steps out of 2000 states"))
    for model in ("past_cap", "held_past_cap"):
        for old in ("engine.json", "cert.json"):
            (cwd / old).unlink(missing_ok=True)
        why = engine["states"](SPOCK, CAP, model, cwd)
        assert why == "stopped after 2001 distinct states" and not (cwd / "engine.json").exists(), why
        found.append(("rejected", f"{model}, which the engine stops at 2001 states"))
    # A state set from elsewhere passes no engine budget, so `capped` counts it again.
    for count, refused in ((2000, False), (2001, True)):
        write(cwd / "engine.json", {"certificate": {"nodes": [0] * count}})
        try:
            assert prove.capped(cwd / "engine.json") == count and not refused
        except ValueError as e:
            assert refused and str(e) == "2001 states, over the cap of 2000", e
        found.append(("rejected" if refused else "accepted", f"a state set of {count} from elsewhere"))
    return found


def audits(_: dict[str, bytes]) -> list[tuple[str, str]]:
    cwd = OUT / "audits"
    cwd.mkdir()
    must(cwd, "Fine", "theorem root : True := trivial\n")
    must(cwd, "Hinted", "import V11Hint\ntheorem root : True := trivial\n")
    must(cwd, "Used", "import V11Hint\ntheorem root : F0.V11.Hint.main = F0.V11.Hint.main := rfl\n")
    must(cwd, "Assumed", "axiom extra : False\ntheorem root : False := extra\n")
    must(cwd, "Witnessed", "import V11Witness\ntheorem root : True := trivial\n")
    ask = '#eval auditFast `root [] "root"\n'
    must(cwd, "FineAudit", "import Fine\nimport V11FastAudit\n" + ask)
    return [("accepted", "a clean root")] + rejected(cwd, "", [
        ("a root that imports the hint writer", "import Hinted\nimport V11FastAudit\n", ask,
         "search or second reader under root"),
        ("a root that uses the hint writer", "import Used\nimport V11FastAudit\n", ask,
         "search or second reader under root"),
        ("a root that imports the trace reader", "import Witnessed\nimport V11FastAudit\n", ask,
         "search or second reader under root"),
        ("a root with an axiom of its own", "import Assumed\nimport V11FastAudit\n", ask,
         "unexpected axiom extra"),
        ("a root that skips the checker", "import Fine\nimport V11FastAudit\n",
         '#eval auditFast `root [``F0.V11.read] "root"\n', "does not use F0.V11.read"),
    ])


def main() -> None:
    OUT.mkdir(parents=True)
    graphs = v11["export"](DUMP)
    with ThreadPoolExecutor(limited(6)) as pool:
        groups = list(pool.map(lambda f: (f.__name__, f(graphs)), (
            safe, constrained, stepped, steady, replays, starts, around, cap, trace, audits)))
    lines = [f"{group}\t{kind}\t{label}" for group, found in groups for kind, label in found]
    (OUT / "controls.tsv").write_text("group\tresult\tcontrol\n" + "\n".join(lines) + "\n")
    print(*lines, sep="\n")
    broken = sum("\taccepted\t" not in line for line in lines)
    print(f"{broken} broken variants refused, {len(lines) - broken} originals accepted")


if __name__ == "__main__":
    main()
