"""Controls of the properties of branching time: certificates, sources, the reader and rules, each broken in one place.

    python3 -B controls.py BUILD OUT LEAN DUMP

- V11BranchControls has the certificates and failures that must not pass, with the kernel as the judge.
- SOURCES changes one place of a source. The kernel then proves what the changed model has: another verdict, the same
  one, or none. The old model is not what the changed source reads as, or the same is judged where the change is about
  something else.
- READINGS changes the reader. The theorems about what the sources of controls/ say must fail.
- RULES changes one place of the meaning or of the checker. The file must then no longer compile, and the first
  declaration that fails must be the theorem that the rule is there for. This shows that the proofs notice the change,
  not that no other proof exists.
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

STAY = "potentially_always(State::offline)"
MUST = "inevitably(State::serving)"
PARK = "possibly(State::parked)"
LAST = "possibly(fn(s: State) { s.phase == 3 })"
WAY = "always_branch(possibly(State::serving))"
BACK = "StandbySync => any { State { route: PrimaryDown }, State { route: Serving } },"
SPLIT = "0 => any { self.move_to(1), self.move_to(2) },"
PARKED = "fn parked(self) -> Bool { self.phase == 1 }"
ONLY = "model ordinary { ..plant; properties = [State::can_park]; }"
HOLDS, OPEN = "3.0 branching holds", "3.0 open"


def park(name: str, new: str, want: str) -> Change:
    return Change(name, "fair_recovery", "ordinary", [(f"{{ {PARK} }}", f"{{ {new} }}")], want)


SOURCES = [
    # The graph
    Change("no way back to the primary", "recovery_routes", "recovery_not_inevitable",
           [(BACK, "StandbySync => State { route: Serving },")], "2.0 branching holds"),
    Change("no way to stay away", "recovery_routes", "can_wait_forever",
           [(BACK, "StandbySync => State { route: Serving },")], "2.0 branching refuted start"),
    Change("a wait on the way to service", "recovery_routes", "recovery_not_inevitable",
           [(BACK, "StandbySync => any { self, State { route: Serving } },")], "2.0 branching holds"),
    Change("a dead end before service", "recovery_routes", "recovery_not_inevitable", [(BACK, "StandbySync => self,")],
           "2.0 branching refuted run 2"),
    Change("the way to the goal is closed", "fair_recovery", "ordinary", [(SPLIT, "0 => self.move_to(2),")],
           "3.0 branching refuted start"),
    # The operator
    Change("always_branch in place of potentially_always", "recovery_routes", "can_wait_forever",
           [(STAY, STAY.replace("potentially_always", "always_branch"))], "2.0 branching refuted path 2"),
    Change("possibly in place of inevitably", "recovery_routes", "recovery_not_inevitable",
           [(MUST, MUST.replace("inevitably", "possibly"))], "2.0 branching holds"),
    park("possibly_next in place of possibly", "possibly_next(State::parked)", HOLDS),
    park("inevitably in place of possibly", "inevitably(State::parked)", "3.0 branching refuted run 3"),
    park("the opposite", f"!{PARK}", "3.0 branching refuted start"),
    park("a predicate written in place", "possibly(fn(s: State) { s.phase == 1 })", HOLDS),
    # A predicate without a value
    Change("a fault at a start", "fair_recovery", "ordinary", [(PARKED, PARKED.replace("self.phase", "1 / self.phase"))],
           "3.0 branching undefined"),
    # One operator inside another
    Change("the other order", "recovery_routes", "every_site_recoverable",
           [(WAY, "possibly(always_branch(State::serving))")], "2.0 branching holds"),
    Change("inevitably in place of the inner possibly", "recovery_routes", "every_site_recoverable",
           [(WAY, f"always_branch({MUST})")], "2.0 branching refuted path 1"),
    Change("a state without a way", "recovery_routes", "every_site_recoverable", [(BACK, "StandbySync => self,")],
           "2.0 branching refuted path 2"),
    Change("one way to close", "reset_cause", "same_open_reader",
           [("any cause: Cause { self.close(cause) }", "self.close(SourceCompleted)")], "3.0 branching refuted start"),
    Change("both at the same next state", "reset_cause", "same_open_reader",
           [("possibly_next(State::completed) && possibly_next(State::withdrew)",
             "possibly_next(State::completed && State::withdrew)")], "3.0 branching refuted start"),
    park("always_branch around possibly", f"always_branch({PARK})", "3.0 branching refuted path 2"),
    park("always around possibly", f"always({PARK})", "3.0 branching refuted path 2"),
    # A bound
    park("a bound", f"within(1) {{ {PARK} }}", HOLDS),
    park("no change at all", f"within(0) {{ {PARK} }}", "3.0 branching refuted start"),
    park("a bound inside", f"always_branch(within(1) {{ {PARK} }})", "3.0 branching refuted path 2"),
    park("two changes", f"within(2) {{ {LAST} }}", HOLDS),
    park("one change too few", f"within(1) {{ {LAST} }}", "3.0 branching refuted start"),
    park("a bound on all along", "within(1) { always_branch(fn(s: State) { s.phase < 3 }) }", HOLDS),
    park("one change too many", "within(2) { always_branch(fn(s: State) { s.phase < 3 }) }", "3.0 branching refuted path 3"),
    park("a deadline to an operator", f"within(1) {{ leads_to(State::repaired, {PARK}) }}", "3.0 branching refuted path 2"),
    # What stays open
    park("possibly_fair within a bound", "within(1) { possibly_fair(State::parked) }", OPEN),
    park("a bound on potentially_always", "within(1) { potentially_always(State::parked) }", OPEN),
    park("a bound on the past", "within(1) { once(State::parked) }", OPEN),
    park("possibly_fair inside", "possibly(possibly_fair(State::parked))", OPEN),
    park("eventually deep inside", "possibly(possibly(eventually(State::parked)))", OPEN),
    park("possibly_fair", "possibly_fair(State::parked)", OPEN),
    park("eventually inside", "possibly(eventually(State::parked))", OPEN),
    park("eventually beside", f"{PARK} && eventually(State::parked)", OPEN),
    park("leads_to beside", f"{PARK} && leads_to(State::parked, State::parked)", OPEN),
    park("the past inside", "possibly(once(State::parked))", OPEN),
    park("two predicates", "possibly(State::parked, State::repaired)", OPEN),
    Change("a fairness", "fair_recovery", "ordinary",
           [(ONLY, ONLY.replace(" }", " fairness = [weakly_fair(State::next)]; }"))], OPEN),
    Change("a constraint", "fair_recovery", "ordinary",
           [(ONLY, ONLY.replace(" }", " constraints = [State::repaired]; }")),
            ("{ self.phase == 1 || self.phase == 2 }", "{ self.phase < 3 }")], "3.0 constrained"),
    # `expect` is no evidence, whether it is missing or wrong.
    Change("expect is taken away", "recovery_routes", "recovery_not_inevitable",
           [("    expect = property(State::must_recover);\n", "")], "2.0 branching refuted run 2", True),
    Change("expect says that a property fails which holds", "fair_recovery", "ordinary",
           [(ONLY, ONLY.replace(" }", " expect = property(State::can_park); }"))], HOLDS, True),
]

RULES = [
    # The checker
    Rule("a number need not go down", "V11BranchCert", "| some k => Nat.blt k n | none => false",
         "| some k => Nat.ble k n | none => false", "nears_some"),
    Rule("a state without a number may be the goal", "V11BranchCert", "| none => !Q v && (steps v).all fun w",
         "| none => true && (steps v).all fun w", "nears_none"),
    Rule("one step from a state without a number may go to one with", "V11BranchCert",
         "| none => !Q v && (steps v).all fun w", "| none => !Q v && (steps v).any fun w", "nears_none"),
    Rule("a dead end reaches the goal", "V11BranchCert", "(!(steps v).all (·.same v) && (steps v).all",
         "(true && (steps v).all", "forces_some"),
    Rule("one step to the goal is enough for every run", "V11BranchCert",
         "(!(steps v).all (·.same v) && (steps v).all fun w", "(!(steps v).all (·.same v) && (steps v).any fun w",
         "forces_some"),
    Rule("waiting stays away from the goal", "V11BranchCert", "(steps v).any fun w => !w.same v && (r.find w).isNone",
         "(steps v).any fun w => true && (r.find w).isNone", "forces_none"),
    Rule("always_branch is read as its opposite", "V11BranchCert",
         "| .alwaysBranch _, .ranked r _, v | .potentiallyAlways _, .ranked r _, v => !(r.find v).isSome",
         "| .alwaysBranch _, .ranked r _, v | .potentiallyAlways _, .ranked r _, v => (r.find v).isSome", "Branch.value_iff"),
    Rule("a step to the same state is a next one", "V11BranchCert",
         "(steps v).any fun w => !w.same v && f.value steps A m w", "(steps v).any fun w => f.value steps A m w",
         "Branch.value_iff"),
    Rule("the numbers are not compared with the steps", "V11BranchCert",
         "| .possibly f, .ranked r m => f.fits steps A all m && all.every (nears steps r (f.value steps A m))",
         "| .possibly f, .ranked r m => f.fits steps A all m && all.every (fun v => true || nears steps r (f.value steps A m) v)",
         "Branch.value_iff"),
    Rule("one start is enough", "V11BranchCert", "c.base.starts.all (j.value c m)", "c.base.starts.any (j.value c m)",
         "holdsW_in"),
    Rule("a run that waits shows a failure", "V11BranchCert", "&& goesOn c.base l) &&", "&& true) &&", "BranchContext.shown_sound"),
    Rule("a predicate may have no value", "V11BranchCert", "all.every j.answered && j.form.fits", "true && j.form.fits",
         "holdsW_in"),
    Rule("a number may be too high for a path", "V11BranchCert",
         "(steps v).all fun w => match r.find w with | some m => Nat.ble n (m + 1)",
         "(steps v).all fun w => match r.find w with | some m => Nat.ble n (m + 2)", "nears_least"),
    Rule("a goal may have a number that is not 0", "V11BranchCert", "(!Q v || Nat.beq n 0) &&", "(!Q v || true) &&",
         "nears_least"),
    Rule("a number may be too high for every run", "V11BranchCert",
         "(steps v).any fun w => !w.same v && match r.find w with | some m => Nat.ble n (m + 1)",
         "(steps v).any fun w => !w.same v && match r.find w with | some m => Nat.ble n (m + 2)", "forces_least"),
    Rule("one change more than the bound", "V11BranchCert", "| some n => Nat.ble n k |", "| some n => Nat.ble n (k + 1) |",
         "soon_near"),
    Rule("a path past the bound shows a failure", "V11BranchCert", "Nat.ble rest.length k &&", "(Nat.ble rest.length k || true) &&",
         "BranchContext.shown_sound"),
    # The meaning
    Rule("possibly asks for a whole run", "V11Branch", "∃ σ, p.Onward v σ ∧ ∃ n, f.At p P (σ n)",
         "∃ σ, p.Onward v σ ∧ ∀ n, f.At p P (σ n)", "Branch.possibly_iff"),
    Rule("inevitably asks for one run", "V11Branch", "∀ σ, p.Onward v σ → ∃ n, f.At p P (σ n)",
         "∃ σ, p.Onward v σ ∧ ∃ n, f.At p P (σ n)", "Branch.potentiallyAlways_iff"),
    Rule("possibly_next asks for any step", "V11Branch", "∃ w ∈ p.edges v, w ≠ v ∧ f.At p P w",
         "∃ w ∈ p.edges v, w = w ∧ f.At p P w", "Branch.no_next"),
    Rule("always_branch within a bound stops a change early", "V11Branch",
         "∀ σ, p.Onward v σ → ∀ n, changed σ 0 n ≤ k →", "∀ σ, p.Onward v σ → ∀ n, changed σ 0 n < k →", "Failing.Shows.start"),
    Rule("inevitably has one change more", "V11Branch", "∀ σ, p.Onward v σ → ∃ n, changed σ 0 n ≤ k ∧",
         "∀ σ, p.Onward v σ → ∃ n, changed σ 0 n ≤ k + 1 ∧", "Failing.Shows.start"),
    Rule("a path that waits is as long as the bound", "V11Branch", "k < tr.length ∧ Changing tr ∧", "k < tr.length ∧ True ∧",
         "Failing.Shows.start"),
    Rule("a property holds at one start", "V11Branch", "sat : ∀ v ∈ c.base.starts, j.At c.base v",
         "sat : ∃ v ∈ c.base.starts, j.At c.base v", "exclusiveW"),
    Rule("a property of the past is read twice", "V11Branch",
         "a.asked.unread && past.all (fun j => !decide (j.at_ = a.query.at_))", "a.asked.unread && past.all (fun _ => true)",
         "further_some"),
]
ONE = "let (p, extra) ← branchFormula env state n d bound owner extra e\n      pure (f p, extra)"
READINGS = [
    # What the reader does instead, and the first theorem that fails of the module that SAID has for it, or V11BranchPlain.
    ("possibly as always_branch", '"possibly" then bounded .possibly', '"possibly" then bounded .alwaysBranch', "road_said"),
    ("possibly_next as possibly", '"possibly_next" then one .possiblyNext e', '"possibly_next" then one .possibly e', "road_said"),
    ("inevitably as possibly", '"inevitably" then bounded .inevitably', '"inevitably" then bounded .possibly', "road_said"),
    ("potentially_always as always_branch", '"potentially_always" then one .potentiallyAlways e',
     '"potentially_always" then one .alwaysBranch e', "road_said"),
    ("always as possibly", '"always" then bounded .alwaysBranch', '"always" then bounded .possibly', "road_said"),
    ("an operator around possibly is left out", ONE, ONE.replace("f p,", "match p with | .possibly _ => p | _ => f p,"), "all_said"),
    ("possibly around an operator is left out", ONE,
     ONE.replace("f p,", "match f p with | .possibly (.alwaysBranch q) => .alwaysBranch q | q => q,"), "all_said"),
    ("a bound is left out", "one (bound.elim f g) e", "one (bound.elim f fun i => (fun _ => f) (g i)) e", "near_said"),
    ("the outer bound counts", "branchFormula env state n d (some i) owner extra e",
     "branchFormula env state n d (some (bound.getD i)) owner extra e", "near_said"),
    ("a deadline from the start only", "two (fun p q => .alwaysBranch (.implies p (.inevitablyWithin i q))) a b",
     "two (fun p q => .implies p (.inevitablyWithin i q)) a b", "near_said"),
]
SAID = {"all_said": "V11BranchNested", "near_said": "V11BranchBounded"}


def data(model: str) -> str:
    return f"""import V11BranchHelp
{HEADER}open BranchHelp
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(want: str) -> tuple[str, list[str]]:
    """What the kernel must accept of the changed model, and what the audit asks of it."""
    at, *kinds = want.split()
    k = f"⟨{at.replace('.', ', ')}⟩"
    text = """def context : BranchContext := branched% "graph.json" "{model}"
theorem same : BoundW graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""
    states = f'def states : Tree := tree% "cert.json"\ndef marks : Marks := marks% "cert.json" "{at}"\n'
    if "holds" in kinds:
        return text + states + f"""theorem root : SafeW graph model context.base.scope [] [] [{k}] :=
  and% same states ((safeW_nil same).mpr (states% same states)) marks
""", ["F0.V11.readW", "F0.V11.provesW"]
    if "refuted" in kinds:
        return text + states + f"""theorem root : ViolationW graph model context.base.scope {k} (failing% "cert.json" "{at}") :=
  fails% same states (states% same states) marks
""", ["F0.V11.readW", "F0.V11.failsW"]
    if "undefined" in kinds:
        return text + f"""theorem root : ∃ j ∈ context.judged, j.at_ = {k} ∧ ¬ context.Holds j ∧ ∀ e, ¬ context.Fails j e :=
  faultsW_sound (v := context.base.starts.headD (.list [])) kernel_rfl%
""", ["F0.V11.faultsW"]
    return text + f"""theorem root : context.older.older.standings.map (·.1) = [{k}] ∧
    (∀ scope ks ps bs, {k} ∈ bs → ¬ SafeW graph model scope ks ps bs) ∧
      ∀ scope e, ¬ ViolationW graph model scope {k} e :=
  ⟨kernel_rfl%, unbranched same.1 fun j hj => by
    have none : context.judged = [] := rfl
    rw [none] at hj
    cases hj⟩
""", ["F0.V11.readW"]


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
    what = "branched graph model = .ok old.judged" if change.judged_same else "readW graph model = .ok old"
    code, out = lane.compile(d, "Old", data(change.model) + f"""def old : BranchContext := branched% "old.json" "{change.model}"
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


def reading(lane: Lane, what: str, old: str, new: str, first: str) -> list[Row]:
    """The modules with a reader that takes one thing for another. The search and the quoting use that reader too, so only
    what the theorems say of the source can notice."""
    name = f"reading: {what}"
    d = lane.out / slug(name)
    shutil.copytree(lane.out / "models", d, ignore=shutil.ignore_patterns("*.olean", "*.log", "*.lean", "*.src"))
    texts = {"V11Branch": altered("V11Branch", old, new)}
    texts |= {n: (MODULES[n][0] / f"{n}.lean").read_text() for n in ("V11BranchCert", "BranchStatementV11", "V11BranchQuote",
                                                                         "V11BranchHelp")}
    for module, source in texts.items():
        code, out = lane.compile(d, module, source)
        if code:
            return [(name, "FAILED", f"{module}: {out[:300]}")]
    module = SAID.get(first, "V11BranchPlain")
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
    d = lane.out / "models"
    rows = run["models"](lane, d)
    for module in ("V11BranchPlain", "V11BranchBounded"):
        code, out = lane.compile(d, module, (HERE / f"{module}.lean").read_text())
        if code:
            raise SystemExit(out)
    rows += run["proofs"](lane, d, "V11BranchControls", "F0.V11.BranchControls")
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = [*(pool.submit(changed, lane, x) for x in SOURCES), *(pool.submit(rule, lane, x) for x in RULES),
                *(pool.submit(reading, lane, *x) for x in READINGS)]
        rows += [row for job in jobs for row in job.result()]
    run["report"](lane, rows, "branch_controls")


if __name__ == "__main__":
    main()
