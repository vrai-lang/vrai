"""Negative controls: what a start-free load does not say, and what is no proof of one.

    python3 -B controls.py BUILD OUT LEAN DUMP

OUT must not exist yet. The `accepted` theorems show that models without a load, and one that fails, satisfy the
statement. A `rejected` control changes one thing in material that the same run accepts, and passes only if Lean
refuses the file with the expected message. test_rows.py has the controls about rows, which need no Lean.
"""
import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import prove
from prove import HEADER, Load, targets

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
SOURCE = HERE / "controls/start_free.spock"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
MODELS = ("steady", "empty", "faulty", "broken", "held")
KERNEL, MISMATCH = "(kernel)", "ype mismatch"


def module(cwd: Path, name: str, text: str) -> tuple[int, str]:
    (cwd / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", f"-M{prove.sym['MEMORY']}", "-s262144", "-DwarningAsError=true", "-o",
                        f"{name}.olean", f"{name}.lean"], cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=600, env=dict(os.environ, LEAN_PATH=f"{cwd}:{BUILD / 'lib'}"))
    (cwd / f"{name}.log").write_text(r.stdout)
    return r.returncode, r.stdout


def must(cwd: Path, name: str, text: str) -> None:
    code, said = module(cwd, name, text)
    if code:
        raise SystemExit(f"{name} must compile:\n{said[:3000]}")


def says(model: str, slots: str = "", scope: str = ".Full") -> str:
    return f'StartsNotEvaluated graph "{model}" ({scope}) [{slots}] (pendingOf graph "{model}")'


HELD = '("constraints", 3)'


def load(name: str, model: str, context: str, slots: str = "", scope: str = ".Full", place: str = "",
         coverage: str = ".full") -> str:
    """The proof that prove.py writes, with any part of it replaced."""
    at = f'"graph.json" "{model if model in MODELS else "steady"}"'
    return (f"theorem {name} : {says(model, slots, scope)} :=\n"
            f"  startsNotEvaluated (coverage := {coverage}) (c := {context}) (i := {place or f'initPlace% {at}'}) kernel_rfl%"
            f" rfl kernel_rfl%\n    (aroundC (asked% {at}) kernel_rfl% fun _ => kernel_rfl%)\n")


def material() -> Path:
    """What the changes start from: every model satisfies the statement, whatever its `init` does."""
    cwd = OUT / "small"
    cwd.mkdir()
    (cwd / "graph.json").write_bytes(
        subprocess.check_output([DUMP, SOURCE.relative_to(HERE)], cwd=HERE, timeout=90))
    stubs = "".join(f'def {m} : Context := contextStub% "graph.json" "{m}"\n' for m in MODELS)
    facts = "".join(load(f"{m}_loads", m, m, HELD if m == "held" else "") for m in MODELS)
    must(cwd, "Data", f"""import StartFree
import V11Refuse
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
{stubs}{facts}""")
    must(cwd, "Open", f"""import Data
{HEADER}
theorem empty_refused : readC graph "empty" = .error (.stop .emptyStart) := kernel_rfl%
theorem empty_silent : Silent graph "empty" := silent_of_unread kernel_rfl%
theorem faulty_refused : readC graph "faulty" = .error (.stop .initFault) := kernel_rfl%
def listed : Context := ⟨program% "graph.json" "broken", filters% "graph.json" "broken"⟩
theorem broken_fails : Violation graph "broken" .full [listed.base.starts.head!] (.predicateFalse 0) :=
  violation (p := listed.base) ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl%

/-- The statement does not give a load, so no count of starts follows from it. -/
theorem no_load : ¬ ∀ g m scope ks pending, StartsNotEvaluated g m scope ks pending → ∃ c, readC g m = .ok c := by
  intro all
  obtain ⟨c, h⟩ := all _ _ _ _ _ empty_loads
  rw [empty_refused] at h
  cases h

/-- Nor does it give safety, for a model that does load. -/
theorem no_verdict : ¬ ∀ g m scope ks pending, StartsNotEvaluated g m scope ks pending → SafeC g m .full :=
  fun all => exclusiveC (all _ _ _ _ _ broken_loads) (violationC_of_violation broken_fails)
""")
    return cwd


def refused(cwd: Path, prefix: str, head: str, controls: list[tuple[str, str, str]]) -> list[tuple[str, str]]:
    """Lean must refuse each of these files, and for the reason given."""
    def one(job: tuple[int, tuple[str, str, str]]) -> tuple[str, str]:
        i, (label, text, message) = job
        name = f"{prefix}{i}"
        code, said = module(cwd, name, head + text)
        if code == 0 or message not in said:
            return "FAILED", f"{label}: expected {message!r}, got {code}, see {cwd / name}.log"
        return "rejected", label

    with ThreadPoolExecutor(limited(3)) as pool:
        return list(pool.map(one, enumerate(controls)))


def as_more(cwd: Path) -> list[tuple[str, str]]:
    """The statement offered where a verdict, a load or a count of starts is asked for."""
    claim = 'SourceStatementV11.Claim graph "steady" .Full [] (pendingOf graph "steady")'
    return refused(cwd, "More", f"import Data\n{HEADER}\n", [
        ("offered as a claim of safety", f"theorem r : {claim} .safe := steady_loads\n", MISMATCH),
        ("offered as the verdict of a claim", f"theorem r : {claim} .safe :=\n"
         "  SourceStatementV11.claim (coverage := .full) kernel_rfl% steady_loads\n", MISMATCH),
        ("offered as a load", 'theorem r : ∃ c, BoundC graph "steady" .full c := steady_loads\n', MISMATCH),
        ("offered as a load with a count of starts",
         'theorem r : ∃ c, BoundC graph "steady" .full c ∧ c.base.starts.length = 3 := steady_loads\n', MISMATCH),
        ("offered to a proof by a closure", 'theorem r (t : Tree) (a : startsC steady t = true) (b : CleanC steady t t) :\n'
         '    SafeC graph "steady" .full := safeC steady_loads a b\n', MISMATCH),
        ("the context without starts offered as the load",
         'theorem r : BoundC graph "steady" .full steady := ⟨kernel_rfl%, kernel_rfl%⟩\n', KERNEL),
        ("the empty list offered as the starts", "theorem r : ∃ c, BoundC graph \"steady\" .full c ∧ "
         "c.base.starts.length = 0 :=\n  ⟨steady, ⟨kernel_rfl%, kernel_rfl%⟩, rfl⟩\n", KERNEL),
    ])


def as_other(cwd: Path) -> list[tuple[str, str]]:
    """The statement about a source that says something else."""
    base = "{ %s with base := { %s.base with %s } }"
    return refused(cwd, "Other", f"import Data\n{HEADER}\n", [
        ("a constraint that the row does not list", load("r", "held", "held"), KERNEL),
        ("a constraint that the source does not set", load("r", "steady", "steady", HELD), KERNEL),
        ("a constraint at another place", load("r", "held", "held", '("constraints", 4)'), KERNEL),
        ("an omitted setting that the source does not have",
         load("r", "steady", "steady", scope='.Projected ("fairness", 4) []'), KERNEL),
        ("another scope for the semantics",
         load("r", "steady", "steady", coverage='.projected [("fairness", 4)] []'), KERNEL),
        ("a model that is not in the source", load("r", "missing", "steady"), KERNEL),
        ("the context of another model", load("r", "broken", "steady"), KERNEL),
        ("a context without its invariants",
         load("r", "steady", base % ("steady", "steady", "invariants := []")), KERNEL),
        ("a context without its constraints", load("r", "held", "{ held with constraints := [] }", HELD), KERNEL),
        ("a context that lists a start", load("r", "steady", base % ("steady", "steady", "starts := [.int 7]")), MISMATCH),
        ("another action in place of `init`",
         load("r", "steady", "steady", place='(initPlace% "graph.json" "steady") + 1'), KERNEL),
    ])


def audits(cwd: Path) -> list[tuple[str, str]]:
    head = f"import Data\n{HEADER}\n"
    must(cwd, "Fine", head + f"theorem root : {says('steady')} := steady_loads\n")
    must(cwd, "Assumed", head + f"axiom cheat : {says('steady')}\ntheorem root : {says('steady')} := cheat\n")
    must(cwd, "Searched", "import V11Search\n" + head + f"theorem root : {says('steady')} := steady_loads\n")
    must(cwd, "Hinted", "import V11Hint\n" + head + f"theorem root : {says('steady')} := steady_loads\n")
    must(cwd, "Weaker", head + f"theorem root : {says('steady')} ∨ False := .inl steady_loads\n")
    must(cwd, "Supposed", head + f"theorem root (h : {says('steady')}) : {says('steady')} := h\n")
    must(cwd, "Counted", head + """def listed : Context := ⟨program% "graph.json" "steady", filters% "graph.json" "steady"⟩
theorem counted : BoundC graph "steady" .full listed := ⟨kernel_rfl%, kernel_rfl%⟩
""" + f"theorem root : {says('steady')} := (fun _ => steady_loads) counted\n")
    must(cwd, "Bound", head + """def listed : Context := ⟨program% "graph.json" "steady", filters% "graph.json" "steady"⟩
theorem root : ∃ c, BoundC graph "steady" .full c := ⟨listed, kernel_rfl%, kernel_rfl%⟩
""")

    def ask(name: str) -> str:
        return f'import {name}\nimport StartFreeAudit\n#eval auditStartFree `root "root"\n'
    must(cwd, "FineAudit", ask("Fine"))
    if "starts not evaluated" not in (cwd / "FineAudit.log").read_text():
        raise SystemExit("the audit says nothing")
    return [("accepted", "a clean root")] + refused(cwd, "Audit", "", [
        ("a root with an axiom of its own", ask("Assumed"), "unexpected axiom"),
        ("a root that imports a search", ask("Searched"), "search or second reader under root"),
        ("a root that imports the hint writer", ask("Hinted"), "search or second reader under root"),
        ("a root of a weaker statement", ask("Weaker"), "is not the start-free statement"),
        ("a root that supposes its statement", ask("Supposed"), "is not the start-free statement"),
        ("a root that also counts the starts", ask("Counted"), "evaluates the starts"),
        ("a load with its starts, mislabelled as start-free", ask("Bound"), "is not the start-free statement"),
    ])


def rows() -> list[tuple[str, str]]:
    """The rows of the ledger, each with one column changed. prove.py makes the theorem from the row."""
    paths = dict(build=BUILD, out=OUT / "rows", lean=LEAN, dump=DUMP)
    paths["out"].mkdir()
    chosen = {prove.sym["named"](r): r for r in targets()}
    found = []
    for i, (name, change, label, *message) in enumerate((
            ("ewd998::six", dict(constraints="-"), "without its constraint"),
            ("ewd998::six", dict(exclusions="fairness@5,inductive@8,properties@11,rankings@12"), "without its refinement"),
            ("least_circular_substring::medium", dict(exclusions="fairness@6"), "with a setting that it does not have"),
            ("yo_yo_pruning::all_graphs", dict(exclusions="-"), "as full"),
            ("yo_yo_pruning::all_graphs", dict(model="missing"), "under the name of a model that is not there",
             "the model does not load"))):
        case = dict(paths, out=paths["out"] / str(i))
        case["out"].mkdir()
        try:
            Load(chosen[name] | change, case).prove()
        except RuntimeError as e:
            said = next(case["out"].glob("*/Proof.log")).read_text()
            good = str(e).startswith("Proof: 1 ") and (message or [KERNEL])[0] in said and "memory" not in said
            found.append(("rejected" if good else "FAILED", f"the row of {name} {label}"))
        else:
            found.append(("FAILED", f"the row of {name} {label} was proved"))
    return found


def main() -> None:
    OUT.mkdir(parents=True)
    cwd = material()
    groups = [("open", [("accepted", "a model without a start, one whose `init` faults and one that fails")]),
              ("as_more", as_more(cwd)), ("as_other", as_other(cwd)), ("audits", audits(cwd)), ("rows", rows())]
    lines = [f"{group}\t{kind}\t{label}" for group, found in groups for kind, label in found]
    (OUT / "controls.tsv").write_text("group\tresult\tcontrol\n" + "\n".join(lines) + "\n")
    print(*lines, sep="\n")
    counts = Counter(kind for _, found in groups for kind, _ in found)
    print(f"{counts['rejected']} forged or mislabelled proofs refused, {counts['accepted']} originals accepted, "
          f"{counts['FAILED']} controls failed")
    raise SystemExit(counts["FAILED"] > 0)


if __name__ == "__main__":
    main()
