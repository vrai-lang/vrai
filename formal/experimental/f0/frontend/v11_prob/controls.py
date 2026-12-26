"""Controls of the questions about chances: sources, the reader and rules, each broken in one place.

    python3 -B controls.py BUILD OUT LEAN DUMP

- SOURCES changes one place of a source. The kernel then proves what the changed model has: another verdict, the same
  one, or none. The old model is not what the changed source reads as, or the same is judged where the change is about
  something else.
- READINGS changes the reader. The theorems about what the sources say must fail.
- RULES changes one place of the meaning or of the checker. The file must then no longer compile, and the first
  declaration that fails must be the theorem that the rule is there for. This shows that the proofs notice the change,
  not that no other proof exists.

The certificates that must not pass are in V11ProbControls, which run.py compiles.
"""
import runpy
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402

run = runpy.run_path(str(HERE / "run.py"))
past = runpy.run_path(str(HERE.parent / "v11_past/controls.py"))
Lane, Row, MODULES = run["Lane"], run["Row"], run["MODULES"]
Change, Rule, HEADER, slug, failing = (past[x] for x in ("Change", "Rule", "HEADER", "slug", "failing"))

DRAW = "random ack in {false, true} { State { delivered: ack } }"
REFUSAL = "{ require CAN_REFUSE && !self.delivered; self }"
ASK = "almost_surely(eventually(State::arrived))"
ARRIVED = "fn arrived(self) -> Bool { self.delivered }"
START = "State { State { delivered: false } }"
COIN = "    const CAN_REFUSE = false;\n"
LISTED = "    properties = [State::delivery_guaranteed];\n"
EXPECT = "    expect = property(State::delivery_guaranteed);\n"
HOLDS, FAILS, OPEN = "3.0 chances holds", "3.0 chances refuted", "3.0 open"


def coin(name: str, old: str, new: str, want: str, same: bool = False) -> Change:
    return Change(name, "retry_delivery", "fair_coin", [(old, new)], want, same)


def refusal(name: str, old: str, new: str, want: str, same: bool = False) -> Change:
    return Change(name, "retry_delivery", "scheduler_can_refuse", [(old, new)], want, same)


SOURCES = [
    # The choices
    coin("the scheduler may refuse", COIN, COIN.replace("false", "true"), FAILS),
    refusal("the refusal is taken away", REFUSAL, "{ require false && CAN_REFUSE; self }", HOLDS),
    refusal("the refusal is a draw with one outcome", REFUSAL,
            "{ require CAN_REFUSE && !self.delivered; random ack in {false} { State { delivered: ack } } }", FAILS),
    refusal("the refusal may deliver too", REFUSAL,
            f"{{ require CAN_REFUSE && !self.delivered; {DRAW.replace('false, true', 'true, false')} }}", HOLDS),
    refusal("the refusal draws from nothing", REFUSAL,
            "{ require CAN_REFUSE && !self.delivered; random ack in 1..=0 { self } }", HOLDS),
    coin("the coin never delivers", DRAW, DRAW.replace("false, true", "false"), FAILS),
    coin("the coin always delivers", DRAW, DRAW.replace("false, true", "true"), HOLDS),
    coin("delivered at the start", START, START.replace("false", "true"), HOLDS),
    # The question
    refusal("positively_all in place of almost_surely", ASK, ASK.replace("almost_surely", "positively_all"), FAILS),
    refusal("positively_exists in place of almost_surely", ASK, ASK.replace("almost_surely", "positively_exists"), HOLDS),
    refusal("the goal is true from the start", ASK, ASK.replace("State::arrived", "fn(s: State) { !s.delivered }"), HOLDS),
    # A goal without a value
    coin("a fault at the start", ARRIVED, ARRIVED.replace("self.delivered", "1 / (if self.delivered { 1 } else { 0 }) == 1"),
         "3.0 chances undefined"),
    # What stays open
    coin("the scheduler picks in place of the coin", DRAW, DRAW.replace("random", "any"), OPEN),
    coin("the opposite of a question", ASK, f"!{ASK}", OPEN),
    coin("a fairness", LISTED, LISTED + "    fairness = [weakly_fair(State::next)];\n", OPEN),
    # `expect` is no evidence, whether it is missing or wrong.
    refusal("expect is taken away", EXPECT, "", FAILS, True),
    coin("a wrong expect", LISTED, LISTED + EXPECT, HOLDS, True),
]
RULES = [
    # The certificates
    Rule("one choice with a chance is enough", "V11ProbCert", "(choices v).all fun os => os.any (under r n))\n  | none => !Q v",
         "(choices v).any fun os => os.any (under r n))\n  | none => !Q v", "drawsAt_iff"),
    Rule("a state without a choice has a chance", "V11ProbCert", "Q v || (!(choices v).isEmpty && ", "Q v || (true && ", "drawsAt_iff"),
    Rule("a goal may lack a number", "V11ProbCert", "| none => !Q v && ((choices v).isEmpty", "| none => true && ((choices v).isEmpty",
         "drawsAt_iff"),
    Rule("a choice that is lost needs one lost outcome", "V11ProbCert", "(choices v).any fun os => os.all fun o =>",
         "(choices v).any fun os => os.any fun o =>", "drawsAt_iff"),
    Rule("a way to a trap may pass the goal", "V11ProbCert", "T v || (G v && ", "T v || (true && ", "leadsAt_iff"),
    Rule("almost surely is a chance under every scheduler", "V11ProbCert", "| .almostSurely => (x.leads.find v).isNone",
         "| .almostSurely => (x.draws.find v).isSome", "Odds.sound"),
    Rule("one start is enough", "V11ProbCert", "c.base.starts.all (x.value · j.ask)", "c.base.starts.any (x.value · j.ask)", "holdsD_in"),
    Rule("a failure needs no start", "V11ProbCert", "(mem v c.base.starts && !x.value v j.ask)", "(true && !x.value v j.ask)",
         "violationD_in"),
    Rule("a goal may have no value", "V11ProbCert", "all.every j.answered && x.fits", "true && x.fits", "holdsD_in"),
    # The numbers may stay the same
    Rule("a number need not go down", "V11ChanceCert", "| some n => P v ∨ C v ≠ [] ∧ ∀ os ∈ C v, ∃ o ∈ os, ∃ k, r o = some k ∧ k < n",
         "| some n => P v ∨ C v ≠ [] ∧ ∀ os ∈ C v, ∃ o ∈ os, ∃ k, r o = some k ∧ k ≤ n", "draws_chance"),
    # The meaning
    Rule("a chance may be zero", "V11Chance", "∀ p ∈ chance v a, 0 < p", "∀ p ∈ chance v a, 0 ≤ p", "Weights.uniform"),
    Rule("numbers without a bound", "V11Chance", "archimedean : ∀ x : R, ∃ n : Nat, x < (n : R)",
         "archimedean : ∀ x : R, ∃ y : R, x < y", "Rat.below_nat"),
    Rule("a draw from nothing is a choice", "V11Prob", "| .done (w :: ws) _ => some (w :: ws)", "| .done ws _ => some ws",
         "Program.choices_live"),
    Rule("only the first arm counts", "V11Prob", "| some (.arms as) => as.map (run p.prog armFuel [v])",
         "| some (.arms as) => (as.take 1).map (run p.prog armFuel [v])", "Program.rows_transition"),
    Rule("one start decides", "V11Prob", "sat : ∀ v ∈ c.base.starts, j.ask.Always", "sat : ∃ v ∈ c.base.starts, j.ask.Always",
         "exclusiveD"),
    Rule("a question beside an older property", "V11Prob", "f.clauses.isEmpty && as.all (·.asked.unread) &&",
         "f.clauses.isEmpty && as.any (·.asked.unread) &&", "questions_reads"),
    Rule("a question under a fairness", "V11Prob", "if f.clauses.isEmpty && as.all", "if (f.clauses.isEmpty || true) && as.all", "questions_reads"),
]
READINGS = [
    # What the reader does instead, the module that notices, and the first theorem that fails there.
    ("almost_surely as positively_all", 'if f == "almost_surely" then some .almostSurely', 'if f == "almost_surely" then some .positivelyAll',
     "V11ProbTargets", "coin_asks"),
    ("positively_exists as positively_all", 'if f == "positively_exists" then some .positivelyExists',
     'if f == "positively_exists" then some .positivelyAll', "V11ProbTargets", "park_asks"),
    ("any is a draw", "    | .ret _ => !drawn\n    | .any _ (.ret _) => drawn", "    | .ret _ => !drawn\n    | .any _ (.ret _) => true",
     "V11ProbControls", "beside_open"),
    ("no arm needs to draw", "solo d elabFuel a) && es.any id", "solo d elabFuel a)", "V11ProbControls", "plain_open"),
    ("init may draw", "| some c => !mayDraw elabFuel (.mk (.block c.item.body) c.item.span)", "| some _ => true",
     "V11ProbControls", "start_open"),
]


def data(model: str) -> str:
    return f"""import V11ProbHelp
{HEADER}open ProbHelp
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(want: str) -> tuple[str, list[str]]:
    """What the kernel must accept of the changed model, and what the audit asks of it."""
    at, *kinds = want.split()
    k = f"⟨{at.replace('.', ', ')}⟩"
    text = """def context : ProbContext := questioned% "graph.json" "{model}"
theorem same : BoundD graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""
    states = f'def states : Tree := tree% "cert.json"\ndef odds : Odds := odds% "cert.json" "{at}"\n'
    if "holds" in kinds:
        return text + states + f"""theorem root : SafeD graph model context.base.scope [{k}] :=
  yes% same states (safe% same states) odds
""", ["F0.V11.readD", "F0.V11.provesD"]
    if "refuted" in kinds:
        return text + states + f"""theorem root : ViolationD graph model context.base.scope {k} (start% "cert.json" "{at}") :=
  no% same states (safe% same states) odds
""", ["F0.V11.readD", "F0.V11.failsD"]
    if "undefined" in kinds:
        return text + f"""theorem root : ∃ j ∈ context.judged, j.at_ = {k} ∧ ¬ context.Holds j ∧ ∀ v, ¬ context.Fails j v :=
  faultsD_sound (v := context.base.starts.headD (.list [])) kernel_rfl%
""", ["F0.V11.faultsD"]
    return text + f"""theorem root : context.older.older.older.standings.map (·.1) = [{k}] ∧
    (∀ scope qs, {k} ∈ qs → ¬ SafeD graph model scope qs) ∧ ∀ scope v, ¬ ViolationD graph model scope {k} v :=
  ⟨kernel_rfl%, unquestioned same.1 fun j hj => by
    have none : context.judged = [] := rfl
    rw [none] at hj
    cases hj⟩
""", ["F0.V11.readD"]


def changed(lane: Lane, change: Change) -> list[Row]:
    name = change.name
    d = lane.out / slug(name)
    d.mkdir()
    lane.export(d, change.file, "old.json")
    lane.export(d, change.file, "graph.json", change.edits)
    said = lane.search(d, "graph.json", change.model, "cert.json")
    if said != change.want:
        return [(name, "FAILED", said)]
    text, needs = proof(said)
    code, out = lane.compile(d, "Control", data(change.model) + text.replace("{model}", change.model) + "end F0.V11\n")
    if code:
        return [(name, "FAILED", out[:1000])]
    rows = [(name, *row[1:2], said) for row in lane.audit(d, "ControlAudit", ["Control"], {"F0.V11.root": needs})]
    what = "questions graph model = .ok old.judged" if change.judged_same else "readD graph model = .ok old"
    code, out = lane.compile(d, "Old", data(change.model) + f"""def old : ProbContext := questioned% "old.json" "{change.model}"
theorem root : {what} := kernel_rfl%
end F0.V11
""")
    ok = code == 0 if change.judged_same else code != 0 and "(kernel)" in out
    seen = "the same is judged" if code == 0 else "is refused by the kernel" if "(kernel)" in out else out[:300]
    return [*rows, (f"old model: {name}", "ok" if ok else "FAILED", seen)]


def altered(module: str, old: str, new: str) -> str:
    text = (MODULES[module][0] / f"{module}.lean").read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{module} has {text.count(old)} of {old!r}")
    return text.replace(old, new)


def verdict(name: str, module: str, text: str, code: int, out: str, first: str) -> Row:
    at = failing(module, text, out)
    seen = f"fails at {', '.join(dict.fromkeys(at))}" if at else out[:300] or "compiles"
    return name, "ok" if code != 0 and at[:1] == [first] else "FAILED", seen


def reading(lane: Lane, what: str, old: str, new: str, module: str, first: str) -> list[Row]:
    """The modules with a reader that takes one thing for another. The search and the quoting use that reader too, so only
    what the theorems say of the source can notice."""
    name = f"reading: {what}"
    d = lane.out / slug(name)
    shutil.copytree(lane.out / "models", d, ignore=shutil.ignore_patterns("*.log", "*.lean", "*.src"))
    texts = {"V11Prob": altered("V11Prob", old, new)}
    texts |= {n: (MODULES[n][0] / f"{n}.lean").read_text() for n in ("V11ProbCert", "ProbStatementV11", "V11ProbQuote",
                                                                     "V11ProbHelp")}
    if module == "V11ProbControls":
        texts["V11ProbTargets"] = (HERE / "V11ProbTargets.lean").read_text()
    for n, source in texts.items():
        code, out = lane.compile(d, n, source)
        if code:
            return [(name, "FAILED", f"{n}: {out[:300]}")]
    source = (HERE / f"{module}.lean").read_text()
    code, out = lane.compile(d, module, source)
    return [verdict(name, module, source, code, out, first)]


def rule(lane: Lane, change: Rule) -> list[Row]:
    d = lane.out / slug(change.name)
    d.mkdir()
    text = altered(change.module, change.old, change.new)
    code, out = lane.compile(d, change.module, text)
    return [verdict(f"rule: {change.name}", change.module, text, code, out, change.at)]


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    rows = run["models"](lane, lane.out / "models")
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = [*(pool.submit(changed, lane, x) for x in SOURCES), *(pool.submit(rule, lane, x) for x in RULES),
                *(pool.submit(reading, lane, *x) for x in READINGS)]
        rows += [row for job in jobs for row in job.result()]
    run["report"](lane, rows, "prob_controls")


if __name__ == "__main__":
    main()
