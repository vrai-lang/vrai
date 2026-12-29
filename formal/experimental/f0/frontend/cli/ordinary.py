"""Sources with imports, read by ordinary Spock and by Lean. The two have to agree, or Lean gives no verdict."""
from __future__ import annotations

import json
import subprocess
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise

# The other files, what the entry has before its model, and the predicates of the entry.
Case = tuple[dict[str, str], str, list[str]]
# Which linker reads the entry: the pinned one if it can, then the fallback, and the third with a generic function.
ROUTES = {
    "pinned": ("", []),
    "fallback": ("fn pair() -> Bool { let (a, b) = (true, true); a && b }\n", ["pair()"]),
    "imports": ("fn same<T>(x: T) -> T { x }\n", ["same(true)"]),
}
# The violation is past the states that the engine explores before a proof, so nothing but Lean can object.
LATE = """USE
struct State { x: 0..=150000 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { if self.x < 150000 { State { x: self.x + 1 } } else { self } }
    fn small(self) -> Bool { self.x < 140000 || !PREDICATE }
}
model late { init = State::init; next = State::next; invariants = [State::small]; }
"""


def entry(before: str, predicates: list[str], route: str) -> str:
    more, used = ROUTES[route]
    whole = " && ".join(f"({p})" for p in [*predicates, *used])
    return f"""{before}
{more}struct State {{ x: Bool }}
impl State {{
    action init() -> State {{ State {{ x: false }} }}
    action next(self) -> State {{ self }}
    fn holds(self) -> Bool {{ {whole} }}
    fn fails(self) -> Bool {{ !({whole}) }}
}}
model holds {{ init = State::init; next = State::next; invariants = [State::holds]; }}
model fails {{ ..holds; invariants = [State::fails]; }}
"""


class Comparison:
    """Each source gets a folder of its own under FOLDER. A disagreement is printed, and `finish` fails on it."""

    def __init__(self, exercise: Exercise, folder: str) -> None:
        self.exercise, self.folder = exercise, folder
        self.wrong: list[str] = []

    def place(self, name: str, files: dict[str, str], text: str) -> str:
        folder = self.exercise.home / self.folder / name
        folder.mkdir(parents=True)
        for module, source in files.items():
            (folder / f"{module}.spock").write_text(source)
        (folder / "main.spock").write_text(text)
        return str((folder / "main.spock").relative_to(self.exercise.home))

    def ordinary(self, source: str, model: str) -> tuple[str, str]:
        """The kind of the outcome, or `refused` with what Spock says."""
        proc = subprocess.run([self.exercise.binary, "check", source, "--model", model, "--json", "--no-cache"],
                              cwd=self.exercise.home, capture_output=True, text=True, timeout=300)
        kind = json.loads(proc.stdout)["outcome"]["kind"] if proc.stdout else None
        # These models have no explicit expectations. A violated invariant is a mismatch.
        if (kind, proc.returncode) in (("ok", 0), ("invariant", 1)):
            return kind, ""
        if kind == "error" and proc.returncode == 150:
            return "refused", (proc.stdout + proc.stderr).strip()
        return f"unexpected {kind} with exit {proc.returncode}", proc.stderr.strip()

    def expect(self, label: str, source: str, model: str, kind: str, status: str) -> None:
        """Lean's own verdict without a word of the engine, which would hide a wrong one."""
        said, why = self.ordinary(source, model)
        graph = self.exercise.graph(source, self.exercise.home)
        found = self.exercise.finite(dict(graph=graph, model=model, consent=True, limit=4200, engine=None))
        good = said == kind and found["status"] == status
        print("ok" if good else "WRONG", label, model, "ordinary:", said, why[:200], "lean:", found["status"],
              str(found.get("reason", ""))[:200], flush=True)
        if not good:
            self.wrong.append(f"{label} {model}: ordinary {said}, lean {found['status']} {found.get('reason', '')}")

    def late(self, name: str, files: dict[str, str], use: str, predicate: str) -> None:
        """The whole CLI on a model whose violation only Lean can see. PREDICATE is true in ordinary Spock."""
        source = self.place(f"late_{name}", files, LATE.replace("USE", use).replace("PREDICATE", predicate))
        said, why = self.ordinary(source, "late")
        proc = subprocess.run([self.exercise.binary, "check", source, "--model", "late",
                               "--experimental-source-certificate"], cwd=self.exercise.home, stdout=subprocess.PIPE,
                              timeout=3600)
        found = json.loads(proc.stdout)["result"]
        good = said == "invariant" and found["status"] == "unverified" and proc.returncode == 15
        print("ok" if good else "WRONG", "late", name, "ordinary:", said, why[:200],
              "certificate:", found, "exit:", proc.returncode, flush=True)
        if not good:
            self.wrong.append(f"late {name}: ordinary {said}, certificate {found} exit {proc.returncode}")

    def finish(self) -> None:
        # Not an `assert`, which `python3 -O` leaves out.
        if self.wrong:
            raise AssertionError("\n".join(self.wrong))
