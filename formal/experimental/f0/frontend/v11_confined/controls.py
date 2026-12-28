"""Each rule about constraints, broken in one place.

    python3 -B controls.py BUILD OUT LEAN DUMP

BUILD, OUT, LEAN and DUMP are as for run.py. Change one rule in V11Confined, V11ConfinedCert or V11ConfinedFast.
Compile that module, the ones above it and the theorems about the models in turn. One of them must no longer compile, and
the first declaration that fails must be the one that the rule is there for. This shows that the proofs notice the change, not that
no other proof exists. V11ConfinedControls has the certificates that must not pass, and run.py compiles it.
"""
import re
import runpy
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
run = runpy.run_path(str(HERE / "run.py"))
past = runpy.run_path(str(HERE.parent / "v11_past/controls.py"))
Lane, Row, MODULES, failing, slug = run["Lane"], run["Row"], run["MODULES"], past["failing"], past["slug"]
ORDER = ["V11Confined", "V11ConfinedCert", "ConfinedStatementV11", "V11ConfinedQuote", "V11ConfinedFast", "V11ConfinedTargets"]


class Rule(NamedTuple):
    name: str
    module: str
    old: str
    new: str
    at: str  # the module and the first declaration that fails
    follows: tuple[tuple[str, str], ...] = ()  # proofs that only have to follow the new form, so that they are not what fails


CERT, MEANING, FAST = "V11ConfinedCert", "V11Confined", "V11ConfinedFast"
RULES = [
    # Initial checks include the excluded starts.
    Rule("the check of the starts skips excluded ones", CERT, "| .initial p => c.base.starts.all fun v => said (j.now p v)",
         "| .initial p => c.base.starts.all fun v => !admitted c.context none v || said (j.now p v)",
         f"{CERT}.ConfinedContext.owes_sound"),
    Rule("a start fails only if it is admitted", MEANING, "| .initial p => ∀ v ∈ c.base.starts, j.now p v = .ok true",
         "| .initial p => ∀ v ∈ c.base.starts, c.context.lets none v = .ok true → j.now p v = .ok true",
         f"{MEANING}.ConfinedContext.exclusive_trace",
         (("exact owed _ behaves.raw\n", "exact owed _ behaves.raw behaves.admitted\n"),)),
    # Invariants also inspect the excluded successors of admitted states.
    Rule("the check of the states skips excluded successors", CERT, "(legal.steps c.base v).all fun w => all.has w || said (j.now p w)",
         "(onward c.context v).all fun w => all.has w || said (j.now p w)",
         f"{CERT}.ConfinedContext.owes_sound"),
    Rule("an excluded successor owes nothing", MEANING, "∀ w ∈ c.base.edges v, j.now p w = .ok true",
         "∀ w ∈ c.base.edges v, c.context.lets (some v) w = .ok true → j.now p w = .ok true",
         f"{MEANING}.ConfinedContext.exclusive_trace"),
    # A step property is judged on every changing step, exits too.
    Rule("the check of the steps skips exits", CERT, "| .step p => all.every fun v => (legal.steps c.base v).all fun w =>",
         "| .step p => all.every fun v => (onward c.context v).all fun w =>",
         f"{CERT}.ConfinedContext.owes_sound"),
    Rule("an exit owes nothing", MEANING, "| .step p => ∀ v, c.context.Within v → ∀ w ∈ c.base.edges v, w ≠ v →",
         "| .step p => ∀ v, c.context.Within v → ∀ w ∈ c.base.edges v, c.context.lets (some v) w = .ok true → w ≠ v →",
         f"{MEANING}.ConfinedContext.exclusive_trace",
         (("rcases behaves.runs n with e | ⟨raw, _⟩\n", "rcases behaves.runs n with e | ⟨raw, ok⟩\n"),
          ("exact owed _ (behaves.within n) _ raw no\n", "exact owed _ (behaves.within n) _ raw ok no\n"))),
    Rule("a stutter breaks a step property", CERT, "!w.same v && denied (j.over p ⟨v, w⟩)", "denied (j.over p ⟨v, w⟩)",
         f"{CERT}.JudgedQ.fails_sound"),
    # Liveness follows admitted starts and steps, and stutters.
    Rule("a behavior may leave the constraints", CERT, "(legal.steps c.base v).filter (admitted c (some v))", "legal.steps c.base v",
         f"{CERT}.mem_onward"),
    Rule("a behavior is any run of the model", MEANING, "w = v ∨ w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true",
         "w = v ∨ w ∈ c.base.edges v",
         f"{MEANING}.Context.Behaves.within"),
    Rule("no behavior stutters", MEANING, "w = v ∨ w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true",
         "w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true",
         f"{CERT}.Context.goes_iff",
         (("    rcases h.runs n with e | ⟨raw, ok⟩\n    · exact e ▸ h.within n\n    · exact .step",
           "    obtain ⟨raw, ok⟩ := h.runs n\n    exact .step"),
          ("      rcases behaves.runs n with e | ⟨raw, _⟩\n      · exact absurd e no\n      · exact owed",
           "      obtain ⟨raw, _⟩ := behaves.runs n\n      exact owed"))),
    Rule("a behavior may begin outside", CERT, "mem (l.run 0) c.base.starts && admitted c.context none (l.run 0) &&",
         "mem (l.run 0) c.base.starts && isOk (c.context.lets none (l.run 0)) &&",
         f"{CERT}.ConfinedContext.refutes_sound"),
    Rule("a product without the stutters", CERT, "(v :: next v).map (x.arcsTo ns v bs i)", "(next v).map (x.arcsTo ns v bs i)",
         f"{CERT}.Product.noneBy"),
    # Fairness: enabled on the raw action, taken on the admitted pair.
    Rule("an unfair lasso refutes", CERT, "&& c.fairness.clauses.all (c.fairness.kept l)", "&& true",
         f"{CERT}.ConfinedContext.fairly_sound"),
    Rule("an action that only leads out is not enabled", CERT, "&& c.fairness.clauses.all (c.fairness.kept l)",
         "&& c.fairness.clauses.all fun k => c.fairness.kept l k || l.steps.states.all fun e => (onward c.context e.1).all e.1.same",
         f"{CERT}.ConfinedContext.fairly_sound"),
    Rule("an action is taken where it is enabled", CERT, "&& c.fairness.clauses.all (c.fairness.kept l)",
         "&& c.fairness.clauses.all fun k => c.fairness.kept l k || l.steps.states.any fun e => !c.fairness.idle k e.1",
         f"{CERT}.ConfinedContext.fairly_sound"),
    Rule("a behavior that refutes need not be fair", MEANING, "  fair : c.fairness.Fair σ\n", "",
         f"{MEANING}.ConfinedContext.exclusive_loop"),
    # A positive needs an admitted start and a fair continuation from every state.
    Rule("a proof without an admitted start", CERT, "c.base.starts.any (admitted c.context none) &&", "!c.base.starts.isEmpty &&",
         f"{CERT}.provesQ_sound"),
    Rule("a proof without ways", CERT, "closesQ c all p.ways &&", "true &&",
         f"{CERT}.provesQ_sound"),
    Rule("the table accepts any supplied way", CERT, "all.every (Recurrence.route c ways)",
         "all.every fun v => Recurrence.route c ways v || (ways.find v).isSome",
         f"{CERT}.closesQ_sound"),
    # Option.all accepts a missing way. Keep the proof for a present way intact.
    Rule("a state may lack a way", CERT, "(ways.find v).any (leadsQ c ways v)",
         "(ways.find v).all (leadsQ c ways v)",
         f"{CERT}.Recurrence.continuation",
         (("Option.any_some", "Option.all_some"),)),
    Rule("a way that never arrives", CERT, "| some x => Nat.blt x.left n |", "| some x => Nat.blt x.left n || true |",
         f"{CERT}.Recurrence.continuation"),
    Rule("a suffix slice skips the fair continuation", FAST, "(p.ways.find v).any (leadsQWith c p.ways v next)", "true",
         f"{FAST}.SuffixQ.checked"),
    Rule("a property holds where nothing goes on", MEANING, "  closed : ∀ v, c.context.Within v → c.Continues v\n", "",
         f"{MEANING}.unclosedQ"),
    # What is not split follows the behaviors, and what is not read is not judged.
    Rule("a part without a proof", CERT, "      | [] => false\n      | x :: xs =>", "      | [] => true\n      | x :: xs =>",
         f"{CERT}.ConfinedContext.owesAll_sound"),
    Rule("a predicate without a value is true", CERT, "  | .ok b => b\n  | _ => false\n", "  | .ok b => b\n  | _ => true\n",
         f"{CERT}.said_iff"),
    Rule("a model without a constraint is judged", MEANING, "if fs.isEmpty then shut .free else",
         "if fs.isEmpty && false then shut .free else",
         f"{MEANING}.confined_fits"),
]


def rule(lane: Lane, change: Rule) -> list[Row]:
    d = lane.out / slug(change.name)
    shutil.copytree(lane.out / "models", d, ignore=shutil.ignore_patterns("*.olean", "*.log", "*.lean"))
    said = "compiles"
    for name in ORDER[ORDER.index(change.module):]:
        place = MODULES[name][0] if name in MODULES else HERE
        text = (place / f"{name}.lean").read_text()
        if name == change.module:
            for old, new in ((change.old, change.new), *change.follows):
                if text.count(old) != 1:
                    raise SystemExit(f"{name} has {text.count(old)} of {old!r}")
                text = text.replace(old, new)
        code, out = lane.compile(d, name, text)
        if code:
            at = failing(name, text, out)
            said = f"{name}.{at[0]}" if at else out[:300]
            break
    return [(f"rule: {change.name}", "ok" if said == change.at else "FAILED", said)]


def main() -> None:
    lane = Lane(sys.argv[1:])
    lane.library()
    rows = run["models"](lane, lane.out / "models")
    limited = past["limited"]
    with ThreadPoolExecutor(limited(4)) as pool:
        rows += [row for job in [pool.submit(rule, lane, x) for x in RULES] for row in job.result()]
    run["past"]["report"](lane, rows, "confined_controls")


if __name__ == "__main__":
    main()
