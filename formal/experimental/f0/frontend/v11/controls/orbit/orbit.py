"""Prove the symmetric models, reduced and unreduced, and break every part of an orbit certificate.

    python3 -B orbit.py BUILD OUT LEAN DUMP

BUILD holds a library made by `just build`. OUT must not exist yet. The searches propose and the kernel
decides. A model passes if the kernel proves its claim from the orbit certificate, proves the same
verdict from a certificate of the unreduced graph, and proves that the two describe the same states
or fail in the same way. A control passes only if the kernel proves that the broken certificate is
false or that the broken source has no verdict, or if Lean rejects the file with the expected message.
"""

import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

from prove import FRONTEND, HEADER, ROOT, coverage, settings, table

MUSEUM = ROOT / "spock/examples/museum_capacity.spock"
RELAY, CLINIC, ORDERS, NAMED, CAPS = (HERE / f"{x}.spock" for x in ("relay", "clinic", "orders", "named", "caps"))
CAP = 2000
JOBS = 6
Row = tuple[str, str, str]
Certificate = dict[str, object]


@dataclass(frozen=True)
class Model:
    """A model that must be proved. `states` counts concrete states, or the states of the trace."""

    source: Path
    name: str
    verdict: str
    states: int
    representatives: int = 0
    failure: tuple[object, ...] = ()


MODELS = [
    Model(MUSEUM, "ticketed_entry", "safe", 7, 3),
    Model(MUSEUM, "open_door", "violation", 4, failure=("false", 0)),
    Model(RELAY, "relay", "safe", 13, 4),
    Model(RELAY, "third_runner", "violation", 4, failure=("false", 1)),
    Model(RELAY, "last_runner", "violation", 4, failure=("deadlock",)),
    Model(CLINIC, "clinic", "safe", 78, 20),
    Model(ORDERS, "unique", "safe", 7, 4),
    Model(ORDERS, "nobody", "violation", 3, failure=("step",)),
    Model(CAPS, "within", "safe", 1296, 126),
    Model(CAPS, "exactly", "safe", 2000, 1001),
]


Edits = tuple[tuple[str, str], ...]


@dataclass(frozen=True)
class Refused:
    """A changed source that `readO` must refuse for the reason `why`."""

    name: str
    edits: Edits
    why: str


SYMMETRY = "    deadlock = false;\n    symmetry = [Runner];"


def setting(name: str, new: str, why: str) -> Refused:
    return Refused(name, ((SYMMETRY, f"    deadlock = false;\n    {new}"),), why)


def constant(value: str) -> Edits:
    return (
        ("type Runner;", "type Runner;\nconst FAST: Set<Runner>;"),
        (SYMMETRY, f"    const FAST = {value};\n{SYMMETRY}"),
    )


# Every change is one to `relay`, which is proved unchanged.
REFUSED = [
    Refused(
        "liveness under symmetry",
        (
            ("    fn held(self)", "    fn ends() -> Temporal { eventually(State::held) }\n\n    fn held(self)"),
            (SYMMETRY, f"{SYMMETRY}\n    properties = [State::ends];"),
        ),
        "liveness under symmetry",
    ),
    Refused(
        "liveness under a symmetry of one atom",
        (
            ("    fn held(self)", "    fn ends() -> Temporal { eventually(State::held) }\n\n    fn held(self)"),
            ("{ada, bea, cy}", "{ada}"),
            (SYMMETRY, f"{SYMMETRY}\n    properties = [State::ends];"),
        ),
        "liveness under symmetry",
    ),
    Refused(
        "two symmetric types",
        (
            ("type Runner;", "type Runner;\ntype Other;"),
            (SYMMETRY, "    deadlock = false;\n    type Other = {x, y};\n    symmetry = [Runner, Other];"),
        ),
        "several symmetric types",
    ),
    Refused("too many renamings", (("{ada, bea, cy}", "{a, b, c, d, e, f, g}"),), "too many renamings"),
    Refused("a constant that holds one of the atoms", constant("{ada}"), "a renaming changes the constant FAST"),
    setting(
        "constraints under symmetry",
        "symmetry = [Runner];\n    constraints = [State::held];",
        "constraints under symmetry",
    ),
    setting("no symmetry", "", "no symmetry"),
    setting("an empty symmetry", "symmetry = [];", "empty symmetry"),
    # The shared validator refuses these before `grouping` reads the setting.
    setting("a Boolean as symmetry", "symmetry = true;", "invalid or unsupported: symmetry"),
    setting("a bare struct as symmetry", "symmetry = State;", "invalid or unsupported: symmetry"),
    setting("a symmetric struct", "symmetry = [State];", "invalid or unsupported: symmetry"),
    setting("one type named twice", "symmetry = [Runner, Runner];", "invalid or unsupported: symmetry"),
]


def changed(source: Path, edits: Edits) -> str:
    text = source.read_text()
    for old, new in edits:
        text = once(text, old, new)
    return text


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"{text.count(old)} places for {old!r}")
    return text.replace(old, new)


def census(source: Path, graph: bytes) -> None:
    """The targets are the source and graph that the corpus pins."""
    [row] = [r for r in table(FRONTEND.parent / "census/files.tsv") if ROOT / r["entry"] == source]
    digests = [hashlib.sha256(x).hexdigest() for x in (source.read_bytes(), graph.removesuffix(b"\n"))]
    if digests != [row["source_sha256"], row["graph_sha256"]]:
        raise ValueError(f"hash drift: {source.name}")


def atom(i: int) -> dict[str, object]:
    return {"k": i, "a": []}


def replaced(xs: list, at: int, x: object) -> list:
    return [*xs[:at], x, *xs[at + 1 :]]


class Lab:
    def __init__(self, build: Path, out: Path, lean: Path, dump: Path) -> None:
        self.build, self.out, self.lean, self.dump = build, out, lean, dump

    def compile(self, d: Path, name: str, text: str, strict: bool = True) -> tuple[int, str]:
        """A timeout stops the run and is never a refusal."""
        (d / f"{name}.lean").write_text(text)
        r = subprocess.run(
            [
                self.lean,
                "-j1",
                "-M12000",
                "-s262144",
                *(["-DwarningAsError=true"] if strict else []),
                "-o",
                f"{name}.olean",
                f"{name}.lean",
            ],
            check=False,
            cwd=d,
            capture_output=True,
            text=True,
            timeout=900,
            env=dict(os.environ, LEAN_PATH=f"{d}:{self.build / 'lib'}"),
        )
        (d / f"{name}.log").write_text(r.stdout + r.stderr)
        return r.returncode, r.stdout + r.stderr

    def export(self, name: str, source: Path, text: str) -> Path:
        d = self.out / re.sub(r"\W+", "_", name)
        src = d / "src/spock/specs"
        src.mkdir(parents=True)
        (src / source.name).write_text(text)
        pinned = source == MUSEUM and text == source.read_text()
        where, path = (ROOT, source.relative_to(ROOT)) if pinned else (d / "src", f"spock/specs/{source.name}")
        graph = subprocess.run([self.dump, path], cwd=where, capture_output=True, check=True, timeout=30).stdout
        if pinned:
            census(source, graph)
        (d / "graph.json").write_bytes(graph)
        return d

    def search(self, d: Path, model: str, module: str) -> dict[str, list[str]]:
        """Run one of the untrusted searches. Returns its lines by key."""
        space = {"V11Search": "Search", "V11OrbitSearch": "OrbitSearch"}[module]
        (d / f"Run{space}.lean").write_text(f"import {module}\ndef main := F0.V11.{space}.main\n")
        r = subprocess.run(
            [self.lean, "-j1", "--run", f"Run{space}.lean", "graph.json", model, str(CAP)],
            check=False,
            cwd=d,
            capture_output=True,
            text=True,
            timeout=300,
            env=dict(os.environ, LEAN_PATH=str(self.build / "lib")),
        )
        (d / f"{space}.log").write_text(r.stdout + r.stderr)
        return {x[0]: x[1:] for x in (line.split("\t") for line in (r.stdout + r.stderr).splitlines())}

    def audit(self, d: Path, module: str, root: str, needs: list[str]) -> bool:
        names = ", ".join(f"``{n}" for n in needs)
        code, out = self.compile(
            d,
            f"{module}_{root}_Audit",
            f"import {module}\nimport V11OrbitAudit\n" f'#eval auditOrbit ``{root} [{names}] "{root}"\n',
        )
        return code == 0 and "legacy 0/0, search 0/0" in out

    def proved(self, name: str, d: Path, module: str, text: str, needs: list[str], root: str = "root") -> Row:
        """Compile and audit one theorem."""
        code, out = self.compile(d, module, text)
        if code:
            return name, "FAILED", line(out, "error")
        good = self.audit(d, module, root, needs)
        return name, "ok" if good else "FAILED", "proved and audited" if good else "audit"

    def rejected(self, name: str, d: Path, module: str, text: str, message: str) -> Row:
        code, out = self.compile(d, module, text)
        return name, "ok" if code and message in out else "FAILED", line(out, message)


def line(out: str, message: str) -> str:
    lines = out.splitlines() or ["no output"]
    return next((x for x in lines if message in x), lines[0])[-150:]


def data(model: str, scope: str) -> str:
    return f"""import V11OrbitQuote
import V11OrbitRefuse
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {scope}
def program : Program := program% "graph.json" "{model}"
def symmetry : Grouping := grouping% "graph.json" "{model}"
def size : Nat := size% "graph.json" "{model}"
def shape : Shape := shape% "graph.json" "{model}"
def context : OrbitContext := ⟨⟨program, []⟩, symmetry, size, shape⟩
theorem bound : BoundO graph model scope context := ⟨kernel_rfl%, kernel_rfl%⟩
"""


READS = ["F0.V11.readO", "F0.V11.prepare"]


class Loaded:
    """A model with its graph, both searches and the module `Data`."""

    def __init__(self, lab: Lab, name: str, source: Path, model: str, text: str | None = None) -> None:
        self.lab, self.model = lab, model
        self.dir = lab.export(name, source, source.read_text() if text is None else text)
        self.orbit = lab.search(self.dir, model, "V11OrbitSearch")
        self.plain = lab.search(self.dir, model, "V11Search")
        if "scope" not in self.orbit:
            raise ValueError(f"{name}: {self.orbit}")
        self.scope = self.orbit["scope"][0]
        code, out = lab.compile(self.dir, "Data", data(model, coverage(self.scope)))
        if code:
            raise ValueError(f"{name}: {out[:400]}")

        others = [x for x in self.scope.split(",") if not x.startswith("symmetry@")]
        self.kept = ",".join(others) or "-"
        kind, position = self.orbit["symmetry"][0].split("@")
        self.grouping = f'⟨{position}, "{kind}"⟩'

    def certificate(self) -> Certificate:
        return json.loads((self.dir / "orbit.json").read_text())

    def write(self, name: str, certificate: Certificate) -> None:
        (self.dir / name).write_text(json.dumps(certificate))

    def head(self, *imports: str) -> str:
        return "".join(f"import {m}\n" for m in ("Data", *imports)) + HEADER + "\n"


CLOSED = """def reps : Reps := reps% "{0}"
def starts : List (List Nat) := starts% "{0}"
def count : Nat := count% "{0}"
"""
BROKEN = """def hops : List Hop := hops% "{0}"
def trace : List V := lifted% "{0}"
def failure : SourceSem.Failure := orbitfailure% "{0}"
"""


def prove_safe(at: Loaded, base: str, states: int) -> tuple[list[Row], str]:
    lab, d = at.lab, at.dir
    proof = CLOSED.format("orbit.json") + f"""
theorem closed : closedO size program shape reps starts count = true := kernel_rfl%
/-- No reachable state fails, every renaming is an automorphism, and there are at most this many states. -/
theorem result : SafeO graph model scope {states} := safeO bound closed
"""
    plain = """def tree : Tree := tree% "cert.json"
theorem unreduced : Safe graph model scope :=
  safe ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl% (kernel_rfl% : clean program tree tree = true)
"""
    same = f"""def expanded : List V := reps.list.flatMap (orbit (.of size) shape)
theorem same : tree.count = {states} ∧ expanded.length = {states} ∧ expanded.all tree.has = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""
    return [
        lab.proved(
            f"{base}: reduced",
            d,
            "Proof",
            at.head() + proof,
            [*READS, "F0.V11.closedO_sound", "F0.V11.lookO"],
            "result",
        ),
        lab.proved(
            f"{base}: unreduced", d, "Plain", at.head() + plain, ["F0.V11.read", "F0.V11.closed_safe"], "unreduced"
        ),
        lab.proved(
            f"{base}: the orbits are the unreduced states",
            d,
            "Same",
            at.head("Proof", "Plain") + same,
            ["F0.V11.orbit"],
            "same",
        ),
    ], f".safe {states}"


def prove_violation(at: Loaded, base: str, states: int) -> tuple[list[Row], str]:
    lab, d = at.lab, at.dir
    proof = BROKEN.format("orbit.json") + """
/-- The lifted trace fails on the unreduced graph, and so does every renaming of it. -/
theorem result : ViolationO graph model scope trace failure :=
  violationO bound (hs := hops) kernel_rfl% kernel_rfl% kernel_rfl%
"""
    plain = """def found : List V := trace% "cert.json"
def fault : SourceSem.Failure := failure% "cert.json"
theorem unreduced : Violation graph model scope found fault :=
  violation (p := program) ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl%
"""
    same = f"""theorem same : failure = fault ∧ trace.length = {states} ∧ found.length = {states} :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""
    return [
        lab.proved(
            f"{base}: reduced",
            d,
            "Proof",
            at.head() + proof,
            [*READS, "F0.V11.brokenO_sound", "F0.V11.broken_sound", "F0.V11.lift"],
            "result",
        ),
        lab.proved(
            f"{base}: unreduced", d, "Plain", at.head() + plain, ["F0.V11.read", "F0.V11.broken_sound"], "unreduced"
        ),
        lab.proved(f"{base}: the same failure as unreduced", d, "Same", at.head("Proof", "Plain") + same, [], "same"),
    ], ".violation trace failure"


def prove(lab: Lab, m: Model) -> list[Row]:
    """The claim from the orbit certificate, the unreduced verdict, and their comparison."""
    base = f"{m.source.stem}::{m.name}"
    at = Loaded(lab, base, m.source, m.name)
    cert, old = at.certificate(), json.loads((at.dir / "cert.json").read_text())
    if m.verdict == "safe":
        want = [str(m.representatives), str(m.states)]
        good = len(cert["reps"]) == m.representatives and cert["count"] == m.states
    else:
        want = [str(m.states)]
        good = cert["failure"] == old["failure"] == list(m.failure)
    good = good and at.orbit.get(m.verdict) == want and at.plain.get(m.verdict, [""])[0] == str(m.states)
    rows, out = (prove_safe if m.verdict == "safe" else prove_violation)(at, base, m.states)
    claim = f"""open OrbitStatementV11
/-- The outcome, with the symmetry that it covers and all that the source sets and it does not cover. -/
theorem claimed : Claim graph model ({settings(at.kept)}) {at.grouping} (SourceStatementV11.pendingOf graph model)
    ({out}) :=
  claim (coverage := scope) kernel_rfl% result
"""
    return [
        (f"{base}: both searches", "ok" if good else "FAILED", f"{m.verdict} {' '.join(want)}"),
        *rows,
        lab.proved(
            f"{base}: claim",
            at.dir,
            "Claim",
            at.head("Proof", "OrbitStatementV11") + claim,
            [*READS, "OrbitStatementV11.uncovered"],
            "claimed",
        ),
    ]


# ---- Broken certificates ----


def closures(lab: Lab) -> list[Row]:
    """Each certificate differs in one place from one that the kernel accepts in the same file."""
    at = Loaded(lab, "closure controls", MUSEUM, "ticketed_entry")
    cert = at.certificate()
    reps, starts = cert["reps"], cert["starts"]

    def moved(at_: int, move: int, perm: list[int]) -> dict[str, object]:
        r = reps[at_]
        return {"reps": replaced(reps, at_, r | {"moves": replaced(r["moves"], move, perm)})}

    inside = "(V.con 0 [.list [{}]])"
    bea = {"v": {"k": 0, "a": [[atom(1)]]}, "moves": [[0, 1, 2], [0, 1, 2], [2, 0, 1]]}
    cases: list[tuple[str, dict[str, object], str]] = [
        (
            "a start permutation that is no bijection",
            {"starts": [[0, 0, 0]]},
            "bijective size [0, 0, 0] = false ∧ (program.starts.map (shape.ren (act [0, 0, 0]))).all reps.has = true",
        ),
        (
            "a step permutation that is no bijection",
            moved(0, 0, [0, 0, 2]),
            f"bijective size [0, 0, 2] = false ∧ reps.has (shape.ren (act [0, 0, 2]) {inside.format('.con 0 []')}) = true",
        ),
        ("a step permutation of too few atoms", moved(0, 0, [0, 1]), "bijective size [0, 1] = false"),
        (
            "a bijection that leads to no representative",
            moved(0, 1, [0, 1, 2]),
            f"bijective size [0, 1, 2] = true ∧ reps.has {inside.format('.con 1 []')} = false",
        ),
        (
            "a representative that is not the least",
            {"reps": [*reps[:2], bea, *reps[2:]], "count": 10},
            f"least (.of size) shape {inside.format('.con 1 []')} = false ∧ concrete (.of size) shape reps = count ∧\n"
            f"    (match lookO (.of size) program shape {inside.format('.con 1 []')} with\n"
            "      | .ok (ws, none) => carried (.of size) shape reps ws [[0, 1, 2], [0, 1, 2], [2, 0, 1]]\n"
            "      | _ => false) = true",
        ),
        (
            "a representative is missing",
            {"reps": [reps[0], reps[2]], "count": 4},
            "concrete (.of size) shape reps = count",
        ),
        ("the start is missing", {"reps": reps[1:], "count": 6}, "concrete (.of size) shape reps = count"),
        (
            "a step is missing",
            {"reps": replaced(reps, 1, reps[1] | {"moves": reps[1]["moves"][:-1]})},
            "concrete (.of size) shape reps = count",
        ),
        ("the count of the representatives", {"count": len(reps)}, "reps.list.length = count"),
        ("a count too high", {"count": 8}, "concrete (.of size) shape reps = 7"),
        ("no representatives", {"reps": [], "starts": starts, "count": 0}, "concrete (.of size) shape reps = count"),
    ]
    first, out = lab.compile(
        at.dir,
        "Accepted",
        at.head()
        + CLOSED.format("orbit.json")
        + "theorem root : closedO size program shape reps starts count = true := kernel_rfl%\n",
    )
    rows = [("the unbroken closure", "ok" if first == 0 else "FAILED", "closed" if first == 0 else out[:200])]
    for i, (name, change, reason) in enumerate(cases):
        at.write(f"closed{i}.json", cert | change)
        parts = ", ".join(["kernel_rfl%"] * (2 + reason.count("∧")))
        rows.append(
            lab.proved(
                name,
                at.dir,
                f"Closed{i}",
                at.head()
                + CLOSED.format(f"closed{i}.json")
                + f"theorem root : closedO size program shape reps starts count = false ∧\n    {reason} :=\n"
                f"  ⟨{parts}⟩\n",
                ["F0.V11.closedO"],
            )
        )
    rows.append(
        lab.rejected(
            "a proof over the count of the representatives",
            at.dir,
            "Forged",
            at.head() + CLOSED.format("orbit.json") + "theorem root : SafeO graph model scope 3 := "
            "safeO bound (kernel_rfl% : closedO size program shape reps starts 3 = true)\n",
            "(kernel)",
        )
    )
    text = (at.dir / "orbit.json").read_text()
    (at.dir / "policy.json").write_text(once(text, "canonical-v11/orbit/1", "canonical-v11/1"))
    rows.append(
        lab.rejected(
            "a certificate of another policy",
            at.dir,
            "Policy",
            at.head() + 'def reps : Reps := reps% "policy.json"\n',
            "certificate policy canonical-v11/1",
        )
    )
    return rows


def traces(lab: Lab) -> list[Row]:
    """The counterexample of `third_runner` needs a composed renaming at every step."""
    at = Loaded(lab, "trace controls", RELAY, "third_runner")
    cert = at.certificate()
    hops, trace = cert["hops"], cert["trace"]
    last = len(hops) - 1
    other = {"k": 0, "a": [{"k": 1, "a": [atom(0)]}, [atom(0), atom(1), atom(2)]]}

    def perm(i: int, p: list[int]) -> dict[str, object]:
        return {"hops": replaced(hops, i, hops[i] | {"perm": p})}

    reduced = "brokenO size program shape hops failure = false"
    lifted = "V.same (.list (lift size shape hops)) (.list trace) = false"
    replay = "broken program trace failure = false"
    cases: list[tuple[str, dict[str, object], str]] = [
        ("the representatives pass for the trace", {"trace": [h["v"] for h in hops]}, f"{lifted} ∧ {replay}"),
        ("the last state of the trace is renamed", {"trace": [other, *trace[1:]]}, f"{lifted} ∧ {replay}"),
        ("the trace runs backwards", {"trace": trace[::-1]}, f"{lifted} ∧ {replay}"),
        ("another bijection at a step", perm(0, [0, 1, 2]), f"{reduced} ∧ bijective size [0, 1, 2] = true"),
        (
            "no bijection at the start",
            perm(last, [0, 0, 0]),
            f"{reduced} ∧ bijective size [0, 0, 0] = false ∧ (program.starts.map (shape.ren (act [0, 0, 0]))).all "
            "(mem · program.starts) = true",
        ),
        ("a step is left out", {"hops": [hops[0], *hops[2:]]}, f"{reduced} ∧ {lifted}"),
        ("the trace stops early", {"hops": hops[1:], "trace": trace[1:]}, f"{reduced} ∧ {replay}"),
        ("the trace begins later", {"hops": hops[:-1], "trace": trace[:-1]}, f"{reduced} ∧ {replay}"),
        ("an empty trace", {"hops": [], "trace": []}, f"{reduced} ∧ {replay}"),
        ("the failure of another slot", {"failure": ["false", 0]}, f"{reduced} ∧ {replay}"),
        ("a deadlock instead", {"failure": ["deadlock"]}, f"{reduced} ∧ {replay}"),
    ]
    rows = []
    for i, (name, change, statement) in enumerate(cases):
        at.write(f"trace{i}.json", cert | change)
        parts = ", ".join(["kernel_rfl%"] * (1 + statement.count("∧")))
        rows.append(
            lab.proved(
                name,
                at.dir,
                f"Trace{i}",
                at.head() + BROKEN.format(f"trace{i}.json") + f"theorem root : {statement} :=\n  ⟨{parts}⟩\n",
                [],
            )
        )
    rows.append(
        lab.rejected(
            "a proof over a forged trace",
            at.dir,
            "Forged",
            at.head()
            + BROKEN.format("trace0.json")
            + "theorem root : ViolationO graph model scope trace failure :=\n  violationO bound "
            "(hs := hops) kernel_rfl% kernel_rfl% kernel_rfl%\n",
            "(kernel)",
        )
    )
    return rows


def cap(lab: Lab, model: str, reps: int, states: int) -> list[Row]:
    """A closed set of representatives that only the cap on concrete states rejects."""
    name = f"{states} concrete states of {reps} orbits"
    at = Loaded(lab, f"cap {model}", CAPS, model)
    if at.orbit.get("safe") != [str(reps), str(states)] or "large" not in at.plain:
        return [(name, "FAILED", f"{at.orbit} {at.plain}")]
    text = at.head() + CLOSED.format("orbit.json") + f"""
theorem root : closedO size program shape reps starts {states} = false ∧
    closedO size program shape reps starts {CAP} = false ∧ closedO size program shape reps starts {reps} = false ∧
    (closedStarts (.of size) program shape && carried (.of size) shape reps program.starts starts &&
      reps.every (goodO (.of size) program shape reps)) = true ∧
    concrete (.of size) shape reps = {states} ∧ Nat.ble reps.list.length stateCap = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""
    return [lab.proved(name, at.dir, "Control", text, ["F0.V11.closedO", "F0.V11.stateCap"])]


# ---- Broken sources ----


def refused(lab: Lab, c: Refused) -> list[Row]:
    d = lab.export(c.name, RELAY, changed(RELAY, c.edits))
    found = lab.search(d, "relay", "V11OrbitSearch")
    if (d / "orbit.json").exists() or c.why not in found.get("refused", [""])[0]:
        return [(c.name, "FAILED", str(found))]
    text = f"""import V11Cert
import V11OrbitRefuse
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
theorem root : SilentO graph "relay" := silentO_of_refused (why := {json.dumps(c.why)}) kernel_rfl%
"""
    row = lab.proved(c.name, d, "Control", text, READS)
    return [(row[0], row[1], found["refused"][0] if row[1] == "ok" else row[2])]


def state(first: dict[str, object], seen: list[int]) -> dict[str, object]:
    """A state of `orders.spock` in which nobody is picked yet."""
    return {"k": 0, "a": [first, [atom(i) for i in seen], atom(0)]}


def some(i: int) -> dict[str, object]:
    return {"k": 1, "a": [atom(i)]}


EMPTY = state(atom(0), [])
# Source, model, the path to a state that a renaming changes, last state first, that renaming, the reason.
UNEVEN = [
    (
        "choose with several matches and no named atom",
        ORDERS,
        "several",
        [state(some(0), [0, 1]), state(some(0), [0]), EMPTY],
        [1, 0],
        "choose has several matches",
    ),
]


def uneven(lab: Lab, spec: tuple) -> list[Row]:
    """The model loads, but the unreduced graph is not symmetric. Then no certificate can exist."""
    name, source, model, path, perm, why = spec
    at = Loaded(lab, name, source, model)
    if (at.dir / "orbit.json").exists() or at.orbit.get("gap", [""])[0] != why:
        return [(name, "FAILED", str(at.orbit))]
    (at.dir / "path.json").write_text(
        json.dumps({"policy": "canonical-v11/1", "model": model, "failure": None, "states": path})
    )
    head = at.head() + 'def path : List V := trace% "path.json"\n'
    return [
        lab.proved(
            name,
            at.dir,
            "Control",
            head + f"""
theorem root : ∀ scope n, ¬ SafeO graph model scope n :=
  unsafeO_of_uneven bound.1 (tr := path) (σ := {perm}) kernel_rfl%
""",
            [*READS, "F0.V11.not_symmetric"],
        ),
        lab.proved(
            f"{name}: the evaluator has no answer",
            at.dir,
            "Gap",
            head + """
theorem root : (match path with
    | v :: _ => walked program path && match lookO (.of size) program shape v with | .gap _ => true | _ => false
    | [] => false) = true := kernel_rfl%
""",
            ["F0.V11.lookO"],
        ),
    ]


def named(lab: Lab) -> list[Row]:
    """A source cannot name an atom. If a program did, the evaluator would have no answer where that atom meets a
    variable, unless the type has only one."""
    name, model = "an atom named in the source", "distinguished"
    d = lab.export(name, NAMED, NAMED.read_text())
    found = lab.search(d, model, "V11OrbitSearch")
    if (d / "orbit.json").exists() or "unknown name ada" not in found.get("refused", [""])[0]:
        return [(name, "FAILED", str(found))]
    head = f"import V11Cert\nimport V11OrbitRefuse\nimport CanonicalQuote\n{HEADER}\n"
    silent = f"""def graph : Surface.Graph := inputGraph% "graph.json"
theorem root : SilentO graph "{model}" := silentO_of_unread kernel_rfl%
"""
    gap = """theorem root :
    (match eqO (.of 3) false [(.atom, .con 1 []), (.plain, .con 0 [])] with | .gap _ => true | _ => false) = true ∧
    (match eqO (.of 1) false [(.atom, .con 0 []), (.plain, .con 0 [])] with
      | .ok (_, .bool b) => b | _ => false) = true := ⟨kernel_rfl%, kernel_rfl%⟩
"""
    return [
        lab.proved(name, d, "Control", head + silent, READS),
        lab.proved(f"{name}: the evaluator has no answer", d, "Gap", head + gap, ["F0.V11.eqO"]),
    ]


def undecided(lab: Lab) -> list[Row]:
    """A quantifier that is false for one atom and faults for another has no answer here."""
    name = "a fault and a false element in one quantifier"
    at = Loaded(lab, name, ORDERS, "fault_or_false")
    good = not (at.dir / "orbit.json").exists() and at.orbit.get("gap") == [
        "a fault that depends on the order of atoms"
    ]
    return [(name, "ok" if good else "FAILED", str(at.orbit.get("gap")))]


def accepted(lab: Lab) -> list[Row]:
    """The other side of `a constant that holds one of the atoms`."""
    name = "a constant that holds all the atoms"
    at = Loaded(lab, name, RELAY, "relay", changed(RELAY, constant("{ada, bea, cy}")))
    good = at.orbit.get("safe") == ["4", "13"] and lab.audit(at.dir, "Data", "bound", READS)
    return [(name, "ok" if good else "FAILED", str(at.orbit.get("safe")))]


# ---- The claim, the audit and the statement ----


def claims(lab: Lab) -> list[Row]:
    """A claim cannot misname the symmetry, or hide what it does not cover."""
    at = Loaded(lab, "claim controls", MUSEUM, "open_door")
    good = f'describes graph model (.Projected ("expect", 7) []) {at.grouping} scope'
    cases = [
        ("a claim of another type", once(good, '"Visitor"', '"Guest"')),
        ("a claim of another position", once(good, "⟨6,", "⟨5,")),
        ("a claim that hides expect", once(good, '.Projected ("expect", 7) []', ".Full")),
        ("a claim that also omits the symmetry", once(good, "[])", '[("symmetry", 6)])')),
        ("a claim of another coverage", once(good, " scope", " .full")),
    ]
    text = at.head("OrbitStatementV11") + "open OrbitStatementV11\n"
    rows = [
        lab.proved(
            "the claim's own description", at.dir, "Good", f"{text}theorem root : {good} = true := kernel_rfl%\n", []
        )
    ]
    return rows + [
        lab.proved(name, at.dir, f"Claim{i}", f"{text}theorem root : {bad} = false := kernel_rfl%\n", [])
        for i, (name, bad) in enumerate(cases)
    ]


def audits(lab: Lab) -> list[Row]:
    d = lab.out / "audits"
    d.mkdir()
    cases = [
        (
            "audit: sorry",
            "import V11OrbitCert\ntheorem root : 1 = 1 := by sorry",
            "",
            "unexpected axiom sorryAx",
            False,
        ),
        (
            "audit: an axiom",
            "import V11OrbitCert\naxiom given : 1 = 2\ntheorem root : 1 = 2 := given",
            "",
            "unexpected axiom given",
            True,
        ),
        (
            "audit: compiled evaluation",
            "import V11OrbitCert\ntheorem root : 2 + 2 = 4 := by native_decide",
            "",
            "unexpected axiom",
            True,
        ),
        (
            "audit: orbit search import",
            "import V11OrbitSearch\ntheorem root : 1 = 1 := rfl",
            "",
            "orbit search imported",
            True,
        ),
        ("audit: search import", "import V11Search\ntheorem root : 1 = 1 := rfl", "", "search or second reader", True),
        (
            "audit: unused reader",
            "import V11OrbitCert\ntheorem root : 1 = 1 := rfl",
            "``F0.V11.readO",
            "does not use",
            True,
        ),
    ]
    rows = []
    for i, (name, text, needs, message, strict) in enumerate(cases):
        code, out = lab.compile(d, f"A{i}", text + "\n", strict)
        if code:
            rows.append((name, "BROKEN", out[:200]))
            continue
        rows.append(
            lab.rejected(
                name,
                d,
                f"A{i}Audit",
                f"import A{i}\nimport V11OrbitAudit\n" f'#eval auditOrbit ``root [{needs}] "A{i}"\n',
                message,
            )
        )
    return rows


# What the lane says of every model, beside the proofs about these ones.
THEOREMS = [
    "F0.V11.interp_ren",
    "F0.V11.lookO_ren",
    "F0.V11.least_unique",
    "F0.V11.covered",
    "F0.V11.closedO_sound",
    "F0.V11.safeO",
    "F0.V11.legalO_sound",
    "F0.V11.brokenO_sound",
    "F0.V11.violationO",
    "F0.V11.exclusiveO",
    "F0.V11.safeC_of_safeO",
    "F0.V11.violationC_of_violationO",
    "F0.V11.silentO_of_refused",
    "F0.V11.not_symmetric",
    "F0.V11.unsafeO_of_uneven",
    *(
        f"OrbitStatementV11.{x}"
        for x in (
            "accounted",
            "claim",
            "claim_fixed",
            "claim_exclusive",
            "claim_symmetry",
            "claim_capped",
            "claim_states",
            "recover_full",
        )
    ),
]


def theorems(lab: Lab) -> list[Row]:
    d = lab.out / "theorems"
    d.mkdir()
    code, out = lab.compile(
        d,
        "Theorems",
        "import V11OrbitAudit\nimport V11OrbitRefuse\nimport OrbitStatementV11\n"
        + "".join(f'#eval auditOrbit ``{x} [] "{x}"\n' for x in THEOREMS),
    )
    seen = set(re.findall(r"AUDIT (\S+): .* legacy 0/0, search 0/0", out))
    return [
        (f"theorem: {x}", "ok" if code == 0 and x in seen else "FAILED", "audited" if x in seen else line(out, x))
        for x in THEOREMS
    ]


MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Step", "V11Orbit"]


def statement(lab: Lab) -> list[Row]:
    """The statement rests on no proof checker, and the check notices one that is added."""
    d = lab.out / "statement"
    d.mkdir()
    allowed = ", ".join(f"`{m}" for m in MEANING)

    def check(name: str, extra: str) -> tuple[int, str]:
        return lab.compile(
            d,
            name,
            f"""import OrbitStatementV11
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
""",
        )

    code, out = check("Statement", "")
    rows = [("the orbit statement rests on no proof checker", "ok" if code == 0 else "FAILED", line(out, "rests on"))]
    for module in ("V11OrbitEval", "V11OrbitCert", "V11OrbitSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        good = code != 0 and "the statement rests on" in out and module in out
        rows.append((f"the orbit statement with {module}", "ok" if good else "FAILED", line(out, "rests on")))
    return rows


def main() -> None:
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    build, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:])
    out.mkdir()
    lab = Lab(build, out, lean, dump)
    jobs: list[tuple[Callable[..., list[Row]], tuple]] = [
        *((prove, (lab, m)) for m in MODELS),
        (closures, (lab,)),
        (traces, (lab,)),
        (cap, (lab, "beyond", 210, 2401)),
        (cap, (lab, "one_more", 1001, 2001)),
        *((refused, (lab, c)) for c in REFUSED),
        *((uneven, (lab, s)) for s in UNEVEN),
        (named, (lab,)),
        (undecided, (lab,)),
        (accepted, (lab,)),
        (claims, (lab,)),
        (audits, (lab,)),
        (theorems, (lab,)),
        (statement, (lab,)),
    ]
    with ThreadPoolExecutor(limited(JOBS)) as pool:
        done = [pool.submit(run, *args) for run, args in jobs]
        parts = [f.result() for f in done]
    proved = [row for part in parts[: len(MODELS)] for row in part]
    controls = [row for part in parts[len(MODELS) :] for row in part]
    with (out / "orbit.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["check", "result", "observed"])
        writer.writerows(proved + controls)
    for row in proved + controls:
        print(*row, sep="\t")
    for name, rows in ((f"checks of {len(MODELS)} models", proved), ("controls", controls)):
        print(f"{sum(r[1] == 'ok' for r in rows)} of {len(rows)} {name} pass")
    raise SystemExit(any(r[1] != "ok" for r in proved + controls))


if __name__ == "__main__":
    main()
