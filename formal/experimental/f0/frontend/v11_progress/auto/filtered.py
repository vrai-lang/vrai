"""Experimental, uncounted symbolic proof under state constraints. No proposals or rank inputs."""
import hashlib
import json
import runpy
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
auto = runpy.run_path(str(HERE / "propose.py"))
check, prove = auto["check"], auto["prove"]
Budget, Watch, Open = auto["Budget"], auto["Watch"], auto["Open"]
P = check["P"]
F = f"{P}.Filter"
NEEDS = ["F0.V11.Fairness.Fair", "F0.V11.judgedOfT", "F0.V11.fairnessOf", f"{P}.served_sound", f"{P}.answered_sound",
         *(f"{F}.{x}" for x in ("read", "proved", "Service.continues", "responds", "admitted_sound", "first_sound", "change_sound"))]


class Filtered(auto["Auto"]):
    def hint(self) -> None:
        if self.found:
            return
        (self.dir / "graph.json").write_bytes(self.request.graph)
        done = self.ask(Budget(self.policy.guess, self.policy.memory), "progress_writer", "request", "graph.json",
                        self.request.model, "request.json", most=self.policy.guess)
        if done.code:
            raise Open("reader", done.killed or done.said)
        found = json.loads((self.dir / "request.json").read_text())
        if not found["constraints"] or found["steps"] is not None or found["refines"]:
            raise Open("reader", "need constraints and no step properties or refinements")
        self.row["exclusions"] = ",".join(f"{k}@{i}" for k, i in found["omitted"]) or "-"
        self.row["constraints"] = ",".join(f"{k}@{i}" for k, i in found["constraints"])
        done = self.ask(Budget(self.policy.search, self.policy.memory), "progress_writer", "graph.json",
                        self.request.model, "progress.json", *self.row["options"].split(), most=self.policy.guess)
        if done.code:
            raise Open("progress", done.killed or done.said)
        # No safety predicates or proposal enter these tracks. Only a complete
        # set of them needs a proof that the declared state shape is inductive.
        self.safe()
        self.found = json.loads((self.dir / "progress.json").read_text())

    def joined_data(self, text: str) -> str:
        text = text.replace("import CanonicalQuote\n", "import CanonicalQuote\nimport FilterQuote\n", 1)
        text += f"""
def compiled := filterData% "graph.json" "{self.request.model}"
def fair := compiled.1
def helper := compiled.2.1
def member : Track {P}.Serve := sym% "progress.json" "member"
def allowed : Track (Option (List Total)) := sym% "progress.json" "allowed"
"""
        for n in range(self.found["count"]):
            text += f"""
def wanted{n} := compiled.2.2.1[{n}]'(by decide)
def request{n} := compiled.2.2.2[{n}]'(by decide)
def answer{n} : Track (List Total) := sym% "progress.json" "answer{n}"
def ready{n} : Track {F}.First := sym% "progress.json" "ready{n}"
def change{n} : Track {F}.Change := sym% "progress.json" "change{n}"
"""
        return text

    def progress(self) -> None:
        self.modules = ["Proof"]
        bare = f"({F}.bare hint)"
        member = self.done("member", f"serveTask ({F}.raw context) {bare} fair helper")
        admit = self.done("allowed", f"Filter.permitTask context {bare} fair helper")
        indices = range(self.found["count"])
        each = "(List.forall_mem_nil _)"
        for n in reversed(indices):
            a = self.done(f"answer{n}", f"answerTask context {bare} wanted{n}")
            r = self.done(f"ready{n}", f"Filter.firstTask context {bare} fair helper wanted{n} request{n}")
            d = self.done(f"change{n}", f"Filter.changeTask context {bare} wanted{n} request{n}")
            item = f"⟨request{n}, answer{n}, ready{n}, change{n}, kernel_rfl%, {a}, {r}, {d}⟩"
            each = f"(List.forall_mem_cons.mpr ⟨{item}, {each}⟩)"
        wanted = ", ".join(f"wanted{n}" for n in indices)
        self.module("Settled", f"""{self.imports()}{prove["HEADER"]}
theorem asked_filter : {F}.read graph model = some (fair, [{wanted}]) := kernel_rfl%

theorem settled : {F}.Claim graph model scope :=
  {F}.proved (l := helper) around same_scope starts steps asked_filter kernel_rfl% kernel_rfl%
    {member} {admit} {each}
""")
        self.module("SettledAudit", f"""import Settled
import SymAudit
{prove["HEADER"]}
example : graph = (inputGraph% "graph.json") := rfl
example : {F}.Claim graph model scope := _root_.settled
#print axioms settled
#eval auditSym `settled [{', '.join('`' + n for n in NEEDS)}] "settled"
""")

    def verify(self) -> None:
        self.hint()
        with Watch(self.policy.proof, self.policy.memory) as watch:
            try:
                self.prove()
            except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
                raise Open("replay", watch.killed or str(e)) from e
        if watch.killed:
            raise Open("replay", watch.killed)


def setup(args: list[str]) -> dict[str, Path]:
    if prove["SAMPLE"]:
        raise ValueError("a sample cannot prove this claim")
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], args, strict=True)}
    check["library"](paths, ["FilterQuote", "FilterHint"], ("FilterHint", "F0.V11.Sym.Make.filterMain"))
    return paths


def run(paths: dict[str, Path], entry: str, model: str) -> Filtered:
    req = auto["Request"](auto["graph_of"](entry, paths["dump"]), model)
    return Filtered(req, Path(entry).stem, paths)


def main() -> None:
    paths = setup(sys.argv[1:6])
    digest = hashlib.sha256(auto["DIGEST"].encode())
    for name in ("auto/filtered.py", "FilterResponse.lean", "FilterTasks.lean", "FilterHint.lean"):
        digest.update((HERE.parent / name).read_bytes())
    print(f"Experimental, uncounted. Policy {digest.hexdigest()[:16]}")
    for name in sys.argv[6:]:
        entry, _, model = name.partition("::")
        try:
            row = run(paths, entry, model)
            row.verify()
            print(f"{name}\tchecked\t{row.cpu:.1f} CPU s", flush=True)
        except (Open, auto["Exhausted"], subprocess.TimeoutExpired, ValueError) as e:
            print(f"{name}\topen\t{e}", flush=True)


if __name__ == "__main__":
    main()
