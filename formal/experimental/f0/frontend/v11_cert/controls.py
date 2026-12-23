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
ROWS = ("spock/specs/real_time_hour_clock.spock", "mc")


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
    must(cwd, "Data", f"import V11Slice\nimport CanonicalQuote\n{FAST}{subject(SAFE[1], '-')}\n"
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
    with ThreadPoolExecutor(JOBS) as pool:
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
    report = json.loads((cwd / "report.json").read_text())
    steps = len(report["trace"]) - 1
    at = f'"graph.json" "{TRACE[1]}"'

    def told(name: str, edit: object) -> str:
        new = copy.deepcopy(report)
        edit(new)
        write(cwd / f"{name}.json", new)
        return f'(rustTrace% {at} "{name}.json")'

    def bump(r: dict[str, object]) -> None:
        r["trace"][4]["state"]["now"] += 1

    def exchange(r: dict[str, object]) -> None:
        r["trace"][3], r["trace"][4] = r["trace"][4], r["trace"][3]
    must(cwd, "Data", f"import V11Witness\nimport CanonicalQuote\n{HEADER}{subject(TRACE[1], '-')}\n"
         f'def trace : List V := rustTrace% {at} "report.json"\n'
         f'def failure : SourceSem.Failure := rustFailure% {at} "report.json"\n'
         f'def places : List Nat := places% {at} "report.json" 0 {steps}\n'
         "/-- Does any place at all make every step hold? -/\n"
         "def possible (tr : List V) : Bool := (tr.zip tr.tail).all fun (w, v) =>\n"
         "  (List.range 64).any fun n => advances program v w n\n"
         "theorem bound : Bound graph model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
         "theorem low : Span program trace 0 4 := span (ns := places.take 4) kernel_rfl%\n"
         f"theorem high : Span program trace 5 {steps - 5} := span (ns := places.drop 5) kernel_rfl%\n")
    found = checks(cwd, "Traces", HEADER, [
        ("the engine's trace", "follows program trace places", True),
        ("its start and its failure", "ends program trace failure", True),
        ("a wrong place", f"follows program trace ({9} :: places.tail)", False),
        ("a place missing leaves a shorter span", f"Nat.beq (places.drop 1).length {steps}", False),
        ("a trace without its last state",
         f"ends program {told('headless', lambda r: r['trace'].pop())} failure", False),
        ("a trace without its first state",
         f"ends program {told('rootless', lambda r: r['trace'].pop(0))} failure", False),
        ("a trace without a middle state",
         f"possible {told('gapped', lambda r: r['trace'].pop(4))}", False),
        ("the same test on the engine's trace", "possible trace", True),
        ("a field changed in one state", f"possible {told('bumped', bump)}", False),
        ("two states exchanged", f"possible {told('exchanged', exchange)}", False),
        ("another failure", "ends program trace .deadlock", False),
        ("another invariant", "ends program trace (.predicateFalse 7)", False),
        ("an empty trace", "ends program [] failure", False),
        ("fewer steps than the trace has", f"Nat.beq trace.length ({steps - 1} + 1)", False),
    ])

    def renamed(name: str, edit: object) -> str:
        told(name, edit)
        return f'"{name}.json"'
    unnamed = renamed("unnamed", lambda r: r["outcome"].update(name="State::other"))
    passing = renamed("passing", lambda r: r.update(outcome={"kind": "ok"}))
    fieldless = renamed("fieldless", lambda r: r["trace"][2]["state"].pop("now"))
    claim = "theorem result : Violation graph model scope trace failure :=\n  replayed "
    return found + rejected(cwd, HEADER, [
        ("spans with a gap", "import Data\n", f"theorem all : Span program trace 0 {steps} :=\n"
         f"  Span.join (n := 4) (k := {steps - 4}) low high\n", "ype mismatch"),
        ("a span offered as the whole trace", "import Data\n",
         claim + "(n := 4) bound low kernel_rfl% kernel_rfl%\n", "(kernel)"),
        ("a span claimed longer than its places", "import Data\n",
         f"theorem all : Span program trace 0 {steps} := span (ns := places.take 4) kernel_rfl%\n",
         "ype mismatch"),
        ("a report of an unknown invariant", "import Data\n",
         f"def f : SourceSem.Failure := rustFailure% {at} {unnamed}\n", "invariant State::other"),
        ("a report without a violation", "import Data\n",
         f"def f : SourceSem.Failure := rustFailure% {at} {passing}\n", "outcome ok"),
        ("a report whose state lacks a field", "import Data\n",
         f"def t : List V := rustTrace% {at} {fieldless}\n", "trace:"),
    ])


def rows(graphs: dict[str, bytes]) -> list[tuple[str, str]]:
    cwd = setup("rows", ROWS, graphs)
    why = engine["states"](SPOCK, ROOT / ROWS[0], ROWS[1], cwd)
    assert not why, why
    hint(cwd, "rule", "graph.json", ROWS[1], "engine.json")
    hint(cwd, "slots", "graph.json", ROWS[1], "2", "0", "4")
    state = json.loads((cwd / "cert.json").read_text())["states"][0]
    slots = json.loads((cwd / "slots_00.json").read_text())["slots"][0]
    code = [[x] for x in state["a"]]
    header = FAST + "open F0.V11.Induct\n"
    old = f"""
theorem reads : (F0.Canonical.read graph model).toOption.isSome = true := kernel_rfl%
def context : F0.Canonical.Context := (F0.Canonical.read graph model).toOption.get reads
def layout : TupleProof.Timer.Layout := timerLayout% "graph.json" "{ROWS[1]}"
"""
    must(cwd, "Data", f"import V11Induct\nimport CanonicalQuote\n{header}"
         f"{subject(ROWS[1], 'properties@6')}{old}"
         "theorem bridge : TupleProof.Timer.Bridge layout context := by timer_kernel\n"
         'def steps : Steps context := timer bridge\nrows "cert.json"\n'
         'def key : V := states% "cert.json" 0\n')

    def at(code: object, ns: object, key: str = "key") -> str:
        return f"agree steps program t_ {code} {key} {ns}"
    late = [code[0], code[1], [99]]
    wrong = [slots[0] + 1, *slots[1:]]
    found = checks(cwd, "Rows", header, [
        ("the first row", at(code, slots), True),
        ("a row at another slot", at(code, wrong), False),
        ("a row with a slot missing", at(code, slots[1:]), False),
        ("a row beside another value", at(code, slots, '(states% "cert.json" 1)'), False),
        ("a value beside another row", at([[code[0][0] + 1], *code[1:]], slots), False),
        ("a row outside the rule's invariant", "(steps.next " + str(late) + ").isSome", False),
    ])
    return found + rejected(cwd, header, [
        ("a layout with another period", "import Data\n",
         "def off : TupleProof.Timer.Layout := { layout with cap := layout.cap + 1 }\n"
         "theorem b : TupleProof.Timer.Bridge off context := by timer_kernel\n", "(kernel)"),
        ("a v1.0 proof used without agreement", "import Data\n",
         "theorem r (h : F0.Canonical.Safe graph model scope) : Safe graph model scope := h\n",
         "ype mismatch"),
    ])


def audits(_: dict[str, bytes]) -> list[tuple[str, str]]:
    cwd = OUT / "audits"
    cwd.mkdir()
    must(cwd, "Fine", "theorem root : True := trivial\n")
    must(cwd, "Hinted", "import V11Hint\ntheorem root : True := trivial\n")
    must(cwd, "Used", "import V11Hint\ntheorem root : F0.V11.Hint.main = F0.V11.Hint.main := rfl\n")
    must(cwd, "Assumed", "axiom extra : False\ntheorem root : False := extra\n")
    ask = '#eval auditFast `root [] "root"\n'
    must(cwd, "FineAudit", "import Fine\nimport V11FastAudit\n" + ask)
    return [("accepted", "a clean root")] + rejected(cwd, "", [
        ("a root that imports the hint writer", "import Hinted\nimport V11FastAudit\n", ask,
         "imports the hint module V11Hint"),
        ("a root that uses the hint writer", "import Used\nimport V11FastAudit\n", ask,
         "uses the hint F0.V11.Hint.main"),
        ("a root with an axiom of its own", "import Assumed\nimport V11FastAudit\n", ask,
         "unexpected axiom extra"),
        ("a root that skips the checker", "import Fine\nimport V11FastAudit\n",
         '#eval auditFast `root [``F0.V11.read] "root"\n', "does not use F0.V11.read"),
    ])


def main() -> None:
    OUT.mkdir(parents=True)
    graphs = v11["export"](DUMP)
    with ThreadPoolExecutor(4) as pool:
        groups = list(pool.map(lambda f: (f.__name__, f(graphs)), (safe, trace, rows, audits)))
    lines = [f"{group}\t{kind}\t{label}" for group, found in groups for kind, label in found]
    (OUT / "controls.tsv").write_text("group\tresult\tcontrol\n" + "\n".join(lines) + "\n")
    print(*lines, sep="\n")
    broken = sum("\taccepted\t" not in line for line in lines)
    print(f"{broken} broken variants refused, {len(lines) - broken} originals accepted")


if __name__ == "__main__":
    main()
