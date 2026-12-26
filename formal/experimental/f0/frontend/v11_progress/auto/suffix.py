"""Experimental symbolic recurrence under quantified restrictions. No credit in the ledger."""
from pathlib import Path

import filtered
from filtered import F, P, check, prove

S = f"{P}.Suffix"
NEEDS = ["F0.V11.Fairness.Fair", "F0.V11.judgedOfT", "F0.V11.expansionOf", f"{P}.servesOn",
         f"{P}.answered_sound", f"{P}.served_sound", f"{F}.admitted_sound",
         *(f"{S}.{x}" for x in ("read", "proved", "constrained_inside", "defined", "cross_run", "separate", "ready", "recurrent"))]


def all_members(items: list[str]) -> str:
    term = "(List.forall_mem_nil _)"
    for item in reversed(items):
        term = f"(List.forall_mem_cons.mpr ⟨{item}, {term}⟩)"
    return term


class Constrained(filtered.Filtered):
    @property
    def restricted(self) -> bool:
        return "restricted" in self.found

    def joined_data(self, text: str) -> str:
        if not self.restricted:
            return super().joined_data(text)
        text = text.replace("import CanonicalQuote\n", "import CanonicalQuote\nimport SuffixQuote\n", 1)
        text += f"""
def compiled := suffixData% "graph.json" "{self.request.model}"
def fair := compiled.1
def limited := compiled.2.1
def wanted := compiled.2.2
def disjoint : Track Unit := sym% "progress.json" "disjoint"
def answer : Track (List Total) := sym% "progress.json" "answer"
def ready : Track {F}.First := sym% "progress.json" "ready"
"""
        for n in range(self.found["fair"]):
            text += f"""
def helper{n} := fair.clauses[{n}]'(by decide)
def member{n} : Track {P}.Serve := sym% "progress.json" "member{n}"
def allowed{n} : Track (Option (List Total)) := sym% "progress.json" "allowed{n}"
"""
        for n in range(self.found["restricted"]):
            text += f"""
def action{n} := limited.clauses[{n}]'(by decide)
def defined{n} : Track Unit := sym% "progress.json" "defined{n}"
"""
        return text

    def progress(self) -> None:
        if not self.restricted:
            return super().progress()
        self.modules = ["Proof"]
        bare = f"({F}.bare hint)"
        helpers, restrictions = range(self.found["fair"]), range(self.found["restricted"])
        service, total = [], []
        for n in helpers:
            member = self.done(f"member{n}", f"serveTask ({F}.raw context) {bare} fair helper{n}")
            admit = self.done(f"allowed{n}", f"Filter.permitTask context ({S}.constrained context hint) fair helper{n}")
            service.append(f"⟨member{n}, allowed{n}, {member}, {admit}⟩")
        for n in restrictions:
            clean = self.done(f"defined{n}", f"Suffix.definedTask context {bare} limited action{n}")
            total.append(f"⟨defined{n}, {clean}⟩")
        goal = self.found["goal"]
        apart = self.done("disjoint", f"Suffix.separateTask context {bare} limited action0 action1")
        atoms = self.done("answer", f"answerTask context {bare} wanted")
        go = self.done("ready", f"Suffix.readyTask context {bare} fair wanted {goal}")
        self.module("Settled", f"""{self.imports()}{prove["HEADER"]}
theorem asked_suffix : {S}.read graph model = some (fair, limited, wanted) := kernel_rfl%
theorem helpers : fair.clauses = [{', '.join(f'helper{n}' for n in helpers)}] := kernel_rfl%
theorem restrictions : limited.clauses = [{', '.join(f'action{n}' for n in restrictions)}] := kernel_rfl%

theorem settled : {S}.Claim graph model scope :=
  {S}.proved (a := action0) (b := action1) (i := {goal})
    around same_scope starts steps asked_suffix kernel_rfl%
    (by rw [helpers]; exact {all_members(service)})
    (by rw [restrictions]; exact {all_members(total)})
    (by rw [restrictions]; exact List.mem_cons_self)
    (by rw [restrictions]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    kernel_rfl% {apart} {atoms} {go}
""")
        self.module("SettledAudit", f"""import Settled
import SymAudit
{prove["HEADER"]}
example : graph = (inputGraph% "graph.json") := rfl
example : {S}.Claim graph model scope := _root_.settled
#print axioms settled
#eval auditSym `settled [{', '.join('`' + n for n in NEEDS)}] "settled"
""")


def setup(args: list[str]) -> dict[str, Path]:
    if prove["SAMPLE"]:
        raise ValueError("a sample cannot prove this claim")
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], args, strict=True)}
    check["library"](paths, [*check["GOALS"], "FilterQuote", "SuffixQuote", "SuffixHint"],
                     ("SuffixHint", "F0.V11.Sym.Make.suffixMain"))
    return paths


def policy() -> str:
    return filtered.policy("auto/fair.py", "auto/suffix.py", "FilterCheck.lean", "ProgressSchedule.lean",
                           "ProgressSuffix.lean", "SuffixCheck.lean", "SuffixTasks.lean", "SuffixRead.lean",
                           "SuffixHint.lean", "SuffixQuote.lean")
