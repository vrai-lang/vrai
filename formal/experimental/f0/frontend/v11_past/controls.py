"""Controls of the past and of deadlines: certificates, sources and rules, each broken in one place.

    python3 -B controls.py BUILD OUT LEAN DUMP

- V11PastControls has the certificates and lassos that must not pass, with the kernel as the judge.
- SOURCES changes one place of a source. The kernel then proves what the changed model has: another verdict, the same
  one, or none. The old model is not what the changed source reads as, or the same is judged where the change is about
  something else.
- READINGS changes how the source is read. The theorems about the models then say something else than the source.
- RULES changes one place of the meaning or of the checker. The file must then no longer compile, and the first
  declaration that fails must be the theorem that the rule is there for. This shows that the proofs notice the change,
  not that no other proof exists. V11PastControls shows for merged histories and for stutters what would go wrong.
"""
import re
import runpy
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
run = runpy.run_path(str(HERE / "run.py"))
Lane, Row, MODULES = run["Lane"], run["Row"], run["MODULES"]
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
namespace F0.V11
"""


class Change(NamedTuple):
    name: str
    file: str
    model: str
    edits: list[tuple[str, str]]
    want: str
    judged_same: bool = False  # the same formula with the same table is judged, whatever else the change does


IN_TIME = "within(2) { leads_to(State::requested, State::released) }"
IN_ONE = "within(1) { leads_to(State::requested, State::released) }"
DRAINING = "Draining => State { phase: Released }"
TWO = "    properties = [State::respond_in_time];\n"
ONCE = "always(State::published ==> once(State::reviewed))"
REVIEWED = "{ self.stage == Reviewed }"
SINCE = "since(State::not_open, State::signed))"
PREVIOUS = "always(State::held ==> prev_distinct(State::not_held))"
STRONG = "always(State::off ==> previously(State::off))"
WEAK = STRONG.replace("previously", "weak_previously")
WARMED = "always(State::on ==> previously(State::warm))"
DISTINCT = "always(State::on ==> prev_distinct(State::warm))"
LATE = "2.0 within 1 refuted 4 at 1"
# Since b440d9b87b, avoid closes a goal-free cycle at or after the trigger. Draining steps back to
# Requested at index 1, so the trace stores three states instead of appending Requested as a fourth.
WAY_BACK = Change("a way back before the goal", "lease_deadline", "two_changes",
                  [(DRAINING, "Draining => any { State { phase: Requested }, State { phase: Released } }")],
                  "2.0 within 2 refuted 3 at 1")
SOURCES = [
    # Deadlines
    Change("the bound of the source becomes 1", "lease_deadline", "two_changes",
           [(IN_TIME, IN_TIME.replace("2", "1"))], LATE),
    Change("the bound of the source becomes 2", "lease_deadline", "one_change", [(IN_ONE, IN_ONE.replace("1", "2"))],
           "2.0 within 2 holds"),
    Change("a dead end before the goal", "lease_deadline", "two_changes", [(DRAINING, "Draining => self")],
           "2.0 within 2 refuted 3 at 1"),
    Change("a wait on the way to the goal", "lease_deadline", "two_changes",
           [(DRAINING, "Draining => any { self, State { phase: Released } }")], "2.0 within 2 holds"),
    WAY_BACK,
    Change("the sides of leads_to change places", "lease_deadline", "two_changes",
           [(IN_TIME, "within(2) { leads_to(State::released, State::requested) }")], "2.0 within 2 refuted 4 at 3"),
    Change("the nearest bound counts", "lease_deadline", "two_changes", [(IN_TIME, "within(1) { " + IN_TIME + " }")],
           "2.0 within 2 holds", True),
    Change("a bounded formula of branching time", "lease_deadline", "two_changes",
           [(IN_TIME, "within(2) { inevitably(State::released) }")], "2.0 open"),
    Change("a deadline under a fairness", "lease_deadline", "two_changes",
           [(TWO, TWO + "    fairness = [weakly_fair(State::next)];\n")], "2.0 open"),
    # The past
    Change("the fast track is opened", "signed_release", "reviewed_release",
           [("const FAST_TRACK = false;", "const FAST_TRACK = true;")], "3.0 past refuted 3 at 2"),
    Change("the fast track is closed", "signed_release", "unsigned_release",
           [("const FAST_TRACK = true;", "const FAST_TRACK = false;")], "3.0 past holds"),
    Change("once becomes historically", "signed_release", "reviewed_release",
           [(ONCE, ONCE.replace("once", "historically"))], "3.0 past refuted 4 at 3"),
    Change("once becomes previously", "signed_release", "reviewed_release",
           [(ONCE, ONCE.replace("once", "previously"))], "3.0 past refuted 4 at 3"),
    Change("a fault that a false guard hides", "signed_release", "reviewed_release",
           [(REVIEWED, "{ 1 / (if self.stage == Draft { 0 } else { 1 }) == 1 && self.stage == Reviewed }")],
           "3.0 past undefined"),
    Change("the sides of since change places", "history_idioms", "skip_native",
           [(SINCE, "since(State::signed, State::not_open))")], "11.0 past holds"),
    Change("prev_distinct of the other predicate", "history_idioms", "unhold_ship_native",
           [(PREVIOUS, PREVIOUS.replace("not_held", "held"))], "11.0 past refuted 2 at 1"),
    Change("no step rebuilds the state", "history_idioms", "unhold_ship_native",
           [("self.cancel(), self.toggle(), self.touch(),", "self.cancel(), self.toggle(),")], "11.0 past holds"),
    # The place before. At the first place there is none, and a stutter makes one.
    Change("previously becomes weak_previously", "previous", "first_strong", [(STRONG, WEAK)], "2.0 past holds"),
    Change("weak_previously becomes previously", "previous", "first_weak", [(WEAK, STRONG)], "2.0 past refuted 1 at 0"),
    Change("previously becomes prev_distinct", "previous", "stutter_strong",
           [(WARMED, WARMED.replace("previously", "prev_distinct"))], "2.0 past holds"),
    Change("prev_distinct becomes previously", "previous", "stutter_distinct",
           [(DISTINCT, DISTINCT.replace("prev_distinct", "previously"))], "2.0 past refuted 4 at 3"),
    Change("previously of two predicates", "previous", "first_strong",
           [(STRONG, STRONG.replace("previously(State::off", "previously(State::off, State::on"))], "2.0 open"),
    Change("previously outside always", "previous", "first_strong", [(STRONG, STRONG.replace("always", "eventually"))],
           "2.0 open"),
    Change("previously under a fairness", "previous", "first_weak",
           [("    properties = [State::off_since_before_if_any];\n",
             "    properties = [State::off_since_before_if_any];\n    fairness = [weakly_fair(State::next)];\n")], "2.0 open"),
    # `expect` is no evidence, whether it is missing or wrong.
    Change("expect is taken away", "lease_deadline", "one_change",
           [("    expect = property(State::respond_in_one);\n", "")], LATE, True),
    Change("expect says that a property fails which holds", "lease_deadline", "two_changes",
           [(TWO, TWO + "    expect = property(State::respond_in_time);\n")], "2.0 within 2 holds", True),
]


class Rule(NamedTuple):
    name: str
    module: str
    old: str
    new: str
    at: str  # the first declaration that fails


NEXT = "ms.all fun m => hs.has w (f.next (A · w) (v.same w) m)"
RULES = [
    Rule("two histories at one state are merged", "V11PastCert", "| some ms => ms.any m.same",
         "| some ms => ms.any fun _ => m.same m", "Histories.has_mem"),
    Rule("one history of a state is followed for all", "V11PastCert", NEXT, NEXT.replace("ms.all", "ms.any"),
         "recalls_sound"),
    Rule("prev_distinct takes a stutter for a change", "V11PastCert", "(if same then m.now else m.left.now)",
         "m.left.now", "memo_sat"),
    Rule("since has its sides changed", "V11PastCert",
         "((q.next A same m.right).now || ((p.next A same m.left).now && m.now))",
         "((p.next A same m.left).now || ((q.next A same m.right).now && m.now))", "memo_sat"),
    Rule("the bound of a certificate is not compared", "V11PastCert", "Nat.beq d.changes k &&", "Nat.beq k k &&",
         "dues_sound"),
    Rule("a dead end meets a deadline", "V11PastCert", "(!((legal.steps p v).all (·.same v)) &&", "(true &&",
         "meets_sound"),
    Rule("a stutter costs a change", "V11Past", "then 0 else 1", "then 1 else 1", "changed_stutter"),
    Rule("prev_distinct means the place before", "V11Past",
         "∃ m, m < n ∧ σ m ≠ σ n ∧ (∀ i, m < i → i ≤ n → σ i = σ n) ∧ p.Sat P σ m", "∃ m, m + 1 = n ∧ p.Sat P σ m",
         "Past.prevDistinct_stutter"),
    Rule("previously is true at the first place", "V11PastCert", "| .previously p => .node false", "| .previously p => .node true",
         "memo_sat"),
    Rule("weak_previously is false at the first place", "V11PastCert", "| .weakPreviously p => .node true",
         "| .weakPreviously p => .node false", "memo_sat"),
    Rule("a stutter makes no place before", "V11PastCert", ".weakPreviously p, m => .node m.left.now",
         ".weakPreviously p, m => .node (if same then m.now else m.left.now)", "memo_sat"),
    Rule("previously means weak_previously", "V11Past", ".previously p, n => ∃ m, m + 1 = n ∧ p.Sat P σ m",
         ".previously p, n => ∀ m, m + 1 = n → p.Sat P σ m", "Past.previously_first"),
    Rule("weak_previously means previously", "V11Past", ".weakPreviously p, n => ∀ m, m + 1 = n → p.Sat P σ m",
         ".weakPreviously p, n => ∃ m, m + 1 = n ∧ p.Sat P σ m", "Past.previously_first"),
    Rule("previously means some earlier place", "V11Past", ".previously p, n => ∃ m, m + 1 = n ∧ p.Sat P σ m",
         ".previously p, n => ∃ m, m < n ∧ p.Sat P σ m", "Past.previously_later"),
]
READINGS = [
    # The name of the operator, what the reader takes it for, and the first theorem of V11PastPrevious that fails.
    ("previously", ".previously", ".weakPreviously", "strong_said"),
    ("weak_previously", ".weakPreviously", ".previously", "weak_said"),
    ("previously", ".previously", ".prevDistinct", "strong_said"),
]


def data(model: str) -> str:
    return f"""import V11PastQuote
import CanonicalQuote
{HEADER}def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(want: str) -> tuple[str, list[str]]:
    """What the kernel must accept of the changed model, and what the audit asks of it."""
    at, *_, last = want.split()
    k = f"⟨{at.replace('.', ', ')}⟩"
    text = """def context : PastContext := timely% "graph.json" "{model}"
theorem same : BoundP graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""
    if last == "holds":
        return text + f"""def states : Tree := tree% "cert.json"
theorem root : SafeP graph model context.base.scope [] [{k}] :=
  holdsP (all := states) (x := kept% "cert.json" "{at}") same
    (closedP (all := states) same ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%))
    kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
""", ["F0.V11.readP", "F0.V11.provesP"]
    if "refuted" in want:
        return text + f"""theorem root : ViolationP graph model context.base.scope {k} (broken% "cert.json" "{at}") :=
  violationP (x := miss% "cert.json" "{at}") same kernel_rfl%
""", ["F0.V11.readP", "F0.V11.brokenP", "F0.V11.violationP"]
    if last == "undefined":
        return text + f"""theorem root : ∃ j ∈ context.judged, j.at_ = {k} ∧ ¬ context.Holds j :=
  faultsP_sound (v := context.base.starts.headD (.list [])) kernel_rfl%
""", ["F0.V11.faultsP"]
    return text + f"""theorem root : context.older.standings.map (·.1) = [{k}] ∧
    (∀ scope ks ps, {k} ∈ ps → ¬ SafeP graph model scope ks ps) ∧ ∀ scope l, ¬ ViolationP graph model scope {k} l :=
  ⟨kernel_rfl%, untimely same.1 fun j hj => by
    have none : context.judged = [] := rfl
    rw [none] at hj
    cases hj⟩
""", ["F0.V11.readP"]


def slug(name: str) -> str:
    return re.sub(r"\W+", "_", name)


def way_back(lane: Lane, d: Path) -> tuple[str, str]:
    """Check the exact cycle and two near misses with the same trigger and distance."""
    text = "import Control\n" + HEADER + """def prior : PastContext := timely% "old.json" "two_changes"
def actual : Loop V := broken% "cert.json" "2.0"
def delay : Miss := miss% "cert.json" "2.0"
def phaseState (k : Nat) : V := .con 0 [.con k []]
-- Close to Held instead, or take the other branch from Draining and stay at Released.
def wrongEdge : Loop V := ⟨[], actual.run 0, [actual.run 1, actual.run 2]⟩
def viaGoal : Loop V := ⟨actual.states, phaseState 3, []⟩
def edgesOk (l : Loop V) : Bool := l.steps.states.all fun e => context.base.goes e.1 e.2
theorem wayBack : actual = ⟨[phaseState 0], phaseState 1, [phaseState 2]⟩ ∧ delay = ⟨1, 2⟩ ∧
    changed actual.run 1 3 = 3 ∧ brokenP prior ⟨2, 0⟩ actual delay = false ∧
    edgesOk wrongEdge = false ∧ brokenP context ⟨2, 0⟩ wrongEdge delay = false ∧
    edgesOk viaGoal = true ∧ goesOn context.base viaGoal = true ∧ brokenP context ⟨2, 0⟩ viaGoal delay = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
end F0.V11
"""
    code, out = lane.compile(d, "WayBack", text)
    if code:
        return "FAILED", out[:1000]
    [(_, status, detail)] = lane.audit(d, "WayBackAudit", ["WayBack"], {"F0.V11.wayBack": ["F0.V11.brokenP"]})
    if status == "ok":
        detail = "audited loop to 1, refused on old model, false edge and goal loop refused"
    return status, detail


def changed(lane: Lane, change: Change) -> list[Row]:
    name = change.name
    d = lane.out / slug(name)
    d.mkdir()
    lane.export(d, change.file, "old.json")
    lane.export(d, change.file, "graph.json", change.edits)
    said = lane.search(d, "graph.json", change.model, "cert.json")
    # Replay and audit independently of the search summary, including its witness length.
    text, needs = proof(said or change.want)
    code, out = lane.compile(d, "Control", data(change.model) + text.replace("{model}", change.model) + "end F0.V11\n")
    if code:
        status, detail = "FAILED", out[:1000]
    else:
        [(_, status, detail)] = lane.audit(d, "ControlAudit", ["Control"], {"F0.V11.root": needs})

    what = "timely graph model = .ok old.judged" if change.judged_same else "readP graph model = .ok old"
    code, out = lane.compile(d, "Old", data(change.model) + f"""def old : PastContext := timely% "old.json" "{change.model}"
theorem root : {what} := kernel_rfl%
end F0.V11
""")
    ok = code == 0 if change.judged_same else code != 0 and "(kernel)" in out
    seen = "the same is judged" if code == 0 else "is refused by the kernel" if "(kernel)" in out else out[:300]
    if status == "ok" and name == WAY_BACK.name:
        status, detail = way_back(lane, d)
    if said != change.want:
        status, detail = "FAILED", f"expected {change.want}, {detail}"
    return [(name, status, f"{said}, {detail}"), (f"old model: {name}", "ok" if ok else "FAILED", seen)]


def failing(name: str, text: str, out: str) -> list[str]:
    """The declarations of the module that have an error, in order."""
    lines = text.splitlines()
    return [next((x.split()[1] for x in reversed(lines[:int(n)]) if x.startswith(("theorem ", "def "))), "nothing")
            for n in re.findall(rf"^{name}\.lean:(\d+):\d+: error", out, re.M)]


def reading(lane: Lane, operator: str, old: str, new: str, first: str) -> list[Row]:
    """The modules with a reader that takes the operator for another one. The search and the quoting use that reader too, so
    only what the theorems say of the source can notice."""
    name = f"reading: {operator} as {new[1:]}"
    d = lane.out / slug(name)
    shutil.copytree(lane.out / "models", d, ignore=shutil.ignore_patterns("*.olean", "*.log", "*.lean"))
    text = (HERE / "V11Past.lean").read_text()
    line = f'if f.text == "{operator}" then one {old} e'
    if text.count(line) != 1:
        raise SystemExit(f"V11Past has {text.count(line)} of {line!r}")
    texts = {n: (MODULES[n][0] / f"{n}.lean").read_text() for n in ("V11PastCert", "PastStatementV11", "V11PastQuote")}
    texts = {"V11Past": text.replace(line, line.replace(old, new)), **texts,
             "V11PastTargets": (HERE / "V11PastTargets.lean").read_text()}
    for module, source in texts.items():
        code, out = lane.compile(d, module, source)
        if code:
            return [(name, "FAILED", f"{module}: {out[:300]}")]
    source = (HERE / "V11PastPrevious.lean").read_text()
    code, out = lane.compile(d, "V11PastPrevious", source)
    at = failing("V11PastPrevious", source, out)
    ok = code != 0 and at[:1] == [first]
    return [(name, "ok" if ok else "FAILED", f"fails at {', '.join(dict.fromkeys(at))}" if at else out[:300] or "compiles")]


def rule(lane: Lane, change: Rule, source: Path | None = None) -> list[Row]:
    d = lane.out / slug(change.name)
    d.mkdir()
    text = ((source or MODULES[change.module][0]) / f"{change.module}.lean").read_text()
    if text.count(change.old) != 1:
        raise SystemExit(f"{change.module} has {text.count(change.old)} of {change.old!r}")
    text = text.replace(change.old, change.new)
    code, out = lane.compile(d, change.module, text)
    at = failing(change.module, text, out)
    ok = code != 0 and bool(at) and at[0] == change.at
    return [(f"rule: {change.name}", "ok" if ok else "FAILED", f"fails at {', '.join(dict.fromkeys(at))}" if at else out[:300]
             or "compiles")]


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    d = lane.out / "models"
    rows = run["models"](lane, d)
    code, out = lane.compile(d, "V11PastTargets", (HERE / "V11PastTargets.lean").read_text())
    if code:
        raise SystemExit(out)
    rows += run["proofs"](lane, d, "V11PastControls", "F0.V11.PastControls")
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = [*(pool.submit(changed, lane, x) for x in SOURCES), *(pool.submit(rule, lane, x) for x in RULES),
                *(pool.submit(reading, lane, *x) for x in READINGS)]
        rows += [row for job in jobs for row in job.result()]
    run["report"](lane, rows, "past_controls")


if __name__ == "__main__":
    main()
