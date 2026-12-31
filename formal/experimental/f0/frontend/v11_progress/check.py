"""Prove the progress properties of a model from a proposed region, rank and helpful clause, without listing a state.

    python3 -B check.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

BUILD holds the library that ../v11_sym/build.py makes and WRITER is its symhint. OUT must not exist yet. What that library
does not have is compiled first, with `progresshint`. For each row of targets.tsv, `v11_sym/prove.py` proves the states.
Then `progresshint` makes the certificates of the proposal, the
kernel checks them, and an audit says what `settled`, the claim of ProgressStatementV11, rests on.

The proposals are written by hand. They are test inputs of the checker and earn no coverage: only a proof whose region, rank
and clause were found from the source alone may count (README.md).
"""
import json
import runpy
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SYM = HERE.parent / "v11_sym"
prove = runpy.run_path(str(SYM / "prove.py"))
v11 = prove["v11"]
NAMES = ("build", "out", "lean", "dump", "writer")
P = "F0.V11.Progress"
MAIN = ("ProgressHint", "F0.V11.Sym.Make.progressMain")
GOALS = ["ProgressAudit", "ProgressProve", "ProgressWindowSym", "ProgressStatementV11", MAIN[0]]


def library(paths: dict[str, Path], goals: list[str], main: tuple[str, str] = MAIN) -> None:
    """Compile what these modules import and BUILD does not have, into a library in OUT, and then the second writer."""
    shared = runpy.run_path(str(HERE / "run.py"))["Shared"]
    build = paths["out"] / "build"
    shutil.copytree(paths["build"] / "src", build / "src")  # Lean follows links, and a source must be under its root
    (build / "lib").mkdir()
    for x in (paths["build"] / "lib").iterdir():
        (build / "lib" / x.name).symlink_to(x)
    paths["build"] = build
    roots = runpy.run_path(str(HERE.parent / "v11/build.py"))
    roots["ROOTS"][:0] = [HERE, HERE.parent / "v11_rank", SYM, HERE.parent / "v11_cert"]
    roots["ROOTS"].append(HERE.parents[1] / "generic")
    graph = roots["closure"](goals)
    todo = [m for m in graph if not (build / "lib" / f"{m.replace('.', '/')}.olean").exists()]
    while todo:
        name = next(m for m in todo if not any(x in todo for x in graph[m]))
        todo.remove(name)
        for part in ("lib", "src"):
            shutil.copy(roots["locate"](name), build / part)
        prove["Model"].run(shared(paths, build / "lib"), name, [*prove["FLAGS"], "-o", f"{name}.olean", f"{name}.lean"],
                           prove["MEMORY"])
    link = runpy.run_path(str(SYM / "native.py"))["link"]
    paths["progress_writer"] = link(build / "src", build / "lib", sorted(roots["closure"]([main[0]])),
                                    paths["out"] / "native", paths["lean"], roots["limited"](8), main)


class Refused(RuntimeError):
    """A writer gave no certificate. The message is the first obligation that it could not close."""


class Progress(prove["Model"]):
    """One row in a directory of its own."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path]) -> None:
        super().__init__(row, paths)
        self.found: dict[str, Any] = {}

    def graph(self, name: str, *adds: str, more: str = "") -> None:
        """The hint also gets the functions that the proposal names, if they are not in the source."""
        if adds and self.row["functions"] != "-":
            adds = (*adds, f"../v11_progress/{self.row['functions']}")
        super().graph(name, *adds, more=more)

    def run(self, name: str, command: list[object], memory: int | None, cwd: Path | None = None) -> str:
        # Model.hint builds the graphs and invokes the safety writer. Use the
        # same predicate selection for this call and the progress proposal.
        if name != "hint" or memory is not None:
            return super().run(name, command, memory, cwd)
        paths = self.paths
        self.paths = {**paths, "writer": paths["progress_writer"]}
        try:
            return super().run(name, ["--shared-safety", *command], memory, cwd)
        finally:
            self.paths = paths

    def hint(self) -> None:
        """Both certificates. The hint's program is that of the second, where the functions of the proposal are linked."""
        super().hint()
        source, model = "graph.json", self.row["model"]
        if self.row["hint"] != "-":
            source, model = "hint.json", self.row["hint"].split("::")[1]
        options = [] if self.row["options"] == "-" else self.row["options"].split()
        safety, before = self.paths, self.cpu
        self.paths = {**safety, "writer": safety["progress_writer"]}
        try:
            self.run("progresshint", ["--shared-progress", "graph.json", self.row["model"], source, model, "cert.json",
                                      HERE / self.row["proposal"], "progress.json", *options], None)
        except RuntimeError as e:
            raise Refused(self.lost() or " ".join(str(e).split())[-400:]) from e
        finally:
            self.paths = safety
        self.adopt()
        self.record["progress_hint_s"] = f"{self.cpu - before:.1f}"

    def adopt(self) -> None:
        """Take both certificates as they are written, with one program."""
        self.found = json.loads((self.dir / "progress.json").read_text())
        cert = json.loads((self.dir / "cert.json").read_text())
        cert["hint"][3] = self.found["program"]
        (self.dir / "cert.json").write_text(json.dumps(cert, separators=(",", ":")))

    def lost(self) -> str | None:
        """What the writer could not close first. It refutes no model: the invariant or the measure may be too weak."""
        path = self.dir / "progress.json.failure"
        if not path.exists():
            return None
        found = json.loads(path.read_text())
        return f"{found['phase']}: {found['obligation']}"

    def module(self, name: str, text: str) -> str:
        """The data of the progress proof joins that of the safety proof, which every piece imports."""
        return super().module(name, self.joined_data(text) if name == "Data" else text)

    def joined_data(self, text: str) -> str:
        at = f'"graph.json" "{self.row["model"]}"'
        lines = [f"""
/-- The fairness of the model and its properties, as the source has them. -/
def fairness : F0.V11.Fairness := fairness% {at}
def rule : Hint := {{ hint with quots := sym% "progress.json" "quots" }}
"""]
        certificate = 'def {0} : Track {1} := sym% "progress.json" "{0}"'.format
        clauses = range(len(self.found["clauses"]))
        lines += [certificate(f"serve{k}", f"{P}.Serve") for k in clauses]
        for n, p in enumerate(self.found["properties"]):
            lines += [f"def wanted{n} : F0.V11.JudgedT := property% {at} {n}", certificate(f"answer{n}", "(List Total)")]
            for m, d in enumerate(p["duties"]):
                name = f"{n}x{m}"
                lines.append(f"def duty{name} : {P}.Duty := duty% {at} {n} {m}")
                if f"preserve{name}" in self.found:
                    lines.append(certificate(f"preserve{name}", "Total"))
                if "window" in d:
                    lines.extend(certificate(f"{step}{name}", f"{P}.Opportunity") for step in ("ready", "open"))
                    lines.append(certificate(f"finish{name}", f"{P}.Reason"))
                    continue
                if d.get("persistent"):
                    lines += [f'def local{name} : Hint := {P}.localHint rule wanted{n} (sym% "progress.json" "cube{name}")',
                              f'def frames{name} : List Frame := sym% "progress.json" "frames{name}"',
                              certificate(f"guard{name}", f"{P}.Admission"), certificate(f"stay{name}", "Land"),
                              certificate(f"goal{name}", f"{P}.Opening")]
                    continue
                lines.append(certificate(f"entry{name}", f"{P}.Opening"))
                if d["measure"] is not None:
                    region, rank, helper = d["measure"][1:]
                    lines += [f"def measure{name} : {P}.Measure := ⟨{region}, {rank}, {helper}⟩",
                              certificate(f"rest{name}", f"{P}.Rest"), certificate(f"near{name}", f"{P}.Reason"),
                              *(certificate(f"fall{name}x{k}", f"{P}.Reason") for k in clauses)]
        imports = "import CanonicalQuote\nimport ProgressProve\nimport ProgressWindowSym\n"
        return text.replace("import CanonicalQuote\n", imports, 1) + "\n".join(lines) + "\n"

    def done(self, name: str, task: str) -> str:
        """Prove a run in pieces. Returns the term for the whole of it."""
        t = self.found[name]
        ranges = self.found[f"{name}Parts"]
        run = self.pieces(f"{name}p", f"{P}.taskRun", f"({P}.{task}) {name}", ranges, prove["piece_weights"](t[1], t[2], ranges))
        return f"({P}.done_of {run} kernel_rfl%)"

    def statement_of(self) -> str:
        """The claim. What the safety proof leaves out beside the properties and the fairness stays left out."""
        rest = [x for x in self.row["exclusions"].split(",") if x.split("@")[0] not in ("-", "properties", "fairness")]
        steps = "none"
        if self.edges:
            # Every step property of the source, in its order. The claim is false of it with any other list.
            names = ", ".join(json.dumps(x) for x in self.setting["names"])
            steps = f"(some ⟨{self.setting['position']}, [{names}]⟩)"
        asked = ", ".join(f"(⟨{p['position']}, {p['index']}⟩, .selected [{', '.join('.' + x for x in p['parts'])}])"
                          for p in self.found["properties"])
        clauses = ", ".join(self.clauses())
        return f"graph model ({v11['settings'](','.join(rest) or '-')}) [] {steps} [] {{}}[{asked}] [{clauses}]"

    def safety(self) -> str:
        """That the model is safe, as `proved` wants it. If the source has step properties, the proof of the steps has to be there
        too: without it the kernel does not take that there are none."""
        free = "(show requests graph model = .ok [] from kernel_rfl%)"
        if self.edges:
            return (f"((safeR_free {free}).mpr (Sym.safeS hint around same_scope starts steps anything properties numbers "
                    "table_starts rfl kept))")
        return (f"({P}.plain (stepFree_sound (g := graph) (m := model) kernel_rfl%)\n      {free} "
                "(Sym.safe hint around same_scope starts steps))")

    def clauses(self) -> list[str]:
        return [f"⟨{str(strong).lower()}, {act}⟩" for strong, act in self.found["clauses"]]

    def window(self, name: str, n: int, keep: str, clauses: list[str], u: int, v: int) -> str:
        k, l = clauses[u], clauses[v]
        args = f"context rule fairness wanted{n} duty{name}.goal {k}"
        ready = self.done(f"ready{name}", f"readyTask {args} {l}")
        opens = self.done(f"open{name}", f"openTask {args} {l}")
        ends = self.done(f"finish{name}", f"finishTask {args}")
        return (f"(.window {keep} rfl {k} {l} ({P}.window_of kernel_rfl% served {u} {v} rfl rfl rfl "
                f"{ready} {opens} {ends}))")

    def progress(self) -> None:
        """Prove the properties from the certificates, and the claim about the source."""
        clauses, before = self.clauses(), self.cpu
        served = ".nil"
        for k in reversed(range(len(clauses))):
            served = f"(.cons serve{k} {self.done(f'serve{k}', f'serveTask context rule fairness {clauses[k]}')} {served})"
        body, each = "", "(List.forall_mem_nil _)"
        for n, p in enumerate(self.found["properties"]):
            duties = "(List.forall_mem_nil _)"
            for m in reversed(range(len(p["duties"]))):
                name, duty = f"{n}x{m}", p["duties"][m]
                if duty.get("persistent"):
                    start = self.done(f"guard{name}", f"guardedStart context local{name} place duty{name} frames{name}")
                    step = self.done(f"stay{name}", f"guardedStep context local{name} frames{name}")
                    goal = self.done(f"goal{name}", f"entryTask context local{name} place wanted{n} ({P}.throughout duty{name}) none")
                    check = (f"({P}.persistent_of (fs := frames{name}) local{name} kernel_rfl% rfl "
                             f"(framed_all kernel_rfl% kernel_rfl%) rfl rfl {start} {step} {goal})")
                    duties = f"(List.forall_mem_cons.mpr ⟨{check}, {duties}⟩)"
                    continue
                keep = "(.inl rfl)"
                if f"preserve{name}" in self.found:
                    step = self.done(f"preserve{name}", f"preserveTask context rule wanted{n} duty{name}.goal")
                    keep = f"(.inr ⟨preserve{name}, {step}⟩)"
                window = duty.get("window")
                if window is not None:
                    check = self.window(name, n, keep, clauses, *window)
                elif duty["measure"] is not None:
                    region = f"(some measure{name}.region)"
                    entry = self.done(f"entry{name}", f"entryTask context rule place wanted{n} duty{name} {region}")
                    about = f"duty{name}.goal measure{name}"
                    falls = ".nil"
                    for k in reversed(range(len(clauses))):
                        run = self.done(f"fall{name}x{k}", f"fallTask context rule fairness wanted{n} {about} {k} {clauses[k]}")
                        falls = f"(.cons fall{name}x{k} {run} {falls})"
                    rest = self.done(f"rest{name}", f"restTask context rule fairness wanted{n} {about}")
                    near = self.done(f"near{name}", f"nearTask context rule wanted{n} {about}")
                    check = f"(.later {keep} rfl measure{name} entry{name} rest{name} near{name} {entry} {rest} {near} {falls})"
                else:
                    entry = self.done(f"entry{name}", f"entryTask context rule place wanted{n} duty{name} none")
                    check = f"(.now {keep} entry{name} {entry})"
                body += f"""
theorem checked{name} : {P}.DutyCheck context rule place fairness wanted{n} duty{name} := {check}
"""
                duties = f"(List.forall_mem_cons.mpr ⟨checked{name}, {duties}⟩)"
            answers = self.done(f"answer{n}", f"answerTask context rule wanted{n}")
            listed = ", ".join(f"duty{n}x{m}" for m in range(len(p["duties"])))
            body += f"""
theorem proved{n} : {P}.Proved context rule place fairness wanted{n} :=
  ⟨⟨answer{n}, {answers}⟩, [{listed}], kernel_rfl%, {duties}⟩
"""
        for n in reversed(range(len(self.found["properties"]))):
            each = f"(List.forall_mem_cons.mpr ⟨proved{n}, {each}⟩)"
        wanted = ", ".join(f"wanted{n}" for n in range(len(self.found["properties"])))
        claim = self.statement_of()
        self.module("Settled", f"""import Proof
{self.imports()}{prove["HEADER"]}
theorem asked_ok : {P}.asks graph model = some (fairness, [{wanted}]) := kernel_rfl%

/-- A fair behavior goes on from every state of the invariant. -/
theorem served : {P}.Serves context rule fairness fairness.clauses := {served}
{body}
/-- **Every property of the source holds**, of what `readT` gives for it. -/
theorem progress : SafeT graph model scope ([{wanted}].map (·.at_)) :=
  {P}.proved hint (sym% "progress.json" "quots") around same_scope starts steps
    {self.safety()}
    asked_ok kernel_rfl% served {each}

/-- **The claim.** The model is safe and each of its properties holds under its fairness, within the stated scope. -/
theorem settled : ProgressStatementV11.Claim {claim.format('[] ')} :=
  ProgressStatementV11.claim (coverage := scope) kernel_rfl% progress
""")
        self.record["progress_s"] = f"{self.cpu - before:.1f}"
        self.module("SettledAudit", f"""import Settled
import ProgressAudit
{prove["HEADER"]}
example : graph = (inputGraph% "graph.json") := rfl
example : model = "{self.row['model']}" := rfl
example : ProgressStatementV11.Claim {claim.format('[] ')} := _root_.settled
#print axioms settled
#eval auditSym `settled (ProgressAudit.progress{' ++ ProgressAudit.steps' if self.edges else ''}) "settled"
""")

    def prove(self) -> None:
        super().prove()
        self.progress()
        self.record["outcome"] = "settled"


def rows(names: list[str], table: str = "targets.tsv") -> list[dict[str, str]]:
    found = v11["table"](HERE / table)
    if names:
        found = [r for r in found if prove["named"](r) in names]
        if {prove["named"](r) for r in found} != set(names):
            raise SystemExit(f"not in {table}")
    return found


def main() -> None:
    paths = {k: Path(x).resolve() for k, x in zip(NAMES, sys.argv[1:6], strict=True)}
    library(paths, GOALS)
    failed = False
    for row in rows(sys.argv[6:]):
        model = Progress(row, paths)
        try:
            model.prove()
            axioms = (model.dir / "SettledAudit.log").read_text().strip()
            print(f"settled\t{prove['named'](row)}\t{model.cpu:.1f} CPU s\tprogress {model.record['progress_s']} CPU s\t"
                  f"peak {model.peak:.0f} MB\n{axioms}", flush=True)
        except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
            failed = True
            print(f"open\t{prove['named'](row)}\t{' '.join(str(e).split())[-1500:]}", flush=True)
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
