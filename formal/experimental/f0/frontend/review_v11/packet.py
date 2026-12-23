"""Rebuild the unsigned v1.1 proposal in a fresh directory. It never writes the checked-in pins.

    python3 -B packet.py OUT

Three questions are kept apart, because each hides what another shows. Which modules does the
statement import? What does each root itself depend on? Are the public types the reviewed ones?
"""
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from types import ModuleType

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
ROOT = HERE.parents[4]


def sibling(name: str, path: str) -> ModuleType:
    """A script of another lane, under its own name: both packets have a `packet.py`."""
    spec = importlib.util.spec_from_file_location(name, FRONTEND / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


review = sibling("review_v101_packet", "review/packet.py")
library = sibling("v11_build", "v11/build.py")
digest, write, LEAN = review.digest, review.write, review.LEAN

FROZEN = "formal/experimental/b0dep/b0-v1-source/"
STATUS = "unsigned, inactive"
STANDARD = ["Classical.choice", "Quot.sound", "propext"]
AUDITED = ("statement.modules", "profile.conf", "Inspect.lean", "Refusals.lean", "statements.tsv", "imports.json")
Graph = dict[str, list[str]]


class Finding(Exception):
    """A named reason to refuse the packet."""

    def __init__(self, check: str, detail: object = "") -> None:
        super().__init__(f"{check}: {detail}")
        self.check = check


@dataclass(frozen=True)
class Profile:
    version: str
    status: str
    statement: str
    roots: list[str]
    public: list[str]
    headlines: list[str]
    proof: list[str]

    def proves(self, module: str) -> bool:
        """Whether the module is on the proof side, where no statement may look."""
        return any(module.startswith(p[:-1]) if p.endswith("*") else module == p for p in self.proof)

    @property
    def draft(self) -> bool:
        return self.version.endswith("-rc0")


def profile(text: str) -> Profile:
    rows = [line.split(" ", 1) for line in text.splitlines() if line and not line.startswith("#")]
    many = lambda key: [value for name, value in rows if name == key]  # noqa: E731
    one = lambda key: many(key)[0] if len(many(key)) == 1 else ""  # noqa: E731
    return Profile(one("version"), one("status"), one("statement"), many("root"), many("public"),
                   many("headline"), many("proof"))


def groups(text: str) -> dict[str, str]:
    rows = [line.split("\t") for line in text.splitlines()]
    found = dict(rows)
    if len(found) != len(rows):
        raise Finding("repeated module")
    return found


def path_of(module: str) -> str:
    path = library.locate(module)
    if path is None:
        raise Finding("unknown module", module)
    return str(path.resolve().relative_to(ROOT))


def source(module: str) -> str:
    return (ROOT / path_of(module)).read_text()


def closure(goal: str, read: Callable[[str], str] = source) -> Graph:
    """Every module of this repository under `goal`, with its direct imports."""
    graph: Graph = {}
    todo = [goal]
    while todo:
        module = todo.pop()
        if module not in graph:
            graph[module] = [m for m in library.IMPORT.findall(read(module))
                             if m.split(".")[0] not in ("Init", "Std", "Lean")]
            todo.extend(graph[module])
    return graph


def pinned() -> dict[str, str]:
    """The 33 inputs of v1.0.1 with their digests, by path. This packet reuses them and never edits them."""
    return json.loads((FRONTEND / "review/pins.json").read_text())["inputs"]


def check_closure(graph: Graph, listed: dict[str, str], policy: Profile) -> None:
    if proof := [m for m in sorted(graph) if policy.proves(m) and not (policy.draft and listed.get(m) == "blocked")]:
        raise Finding("proof-side module", proof)
    if missing := sorted(graph.keys() - listed.keys()):
        raise Finding("unlisted module", missing)
    if absent := sorted(listed.keys() - graph.keys()):
        raise Finding("absent module", absent)
    old = pinned()
    for module, group in listed.items():
        right = "blocked" if policy.proves(module) else "reused-P0" if path_of(module) in old else "new"
        if group != right:
            raise Finding("wrong group", f"{module} is {right}, not {group}")


def check_status(pins: dict, policy: Profile) -> None:
    """Nothing here can sign. A packet that says it is signed or active is refused."""
    if pins["status"] != STATUS or policy.status != STATUS:
        raise Finding("status", pins["status"])
    if not policy.headlines or pins["queue"] != policy.headlines:
        raise Finding("empty review queue" if not policy.headlines or not pins["queue"] else "review queue")
    if pins["version"] != policy.version or not re.fullmatch(r"v1\.1\.0-rc\d+", policy.version):
        raise Finding("version", pins["version"])
    if bool(pins["blocked"]) != policy.draft:
        raise Finding("blocked", f"{policy.version} with blocked modules {pins['blocked']}")


def check_inputs(pins: dict, read: Callable[[str], bytes] = lambda path: (ROOT / path).read_bytes()) -> None:
    """Every P0 and P1 file has its recorded bytes, and P0 is that of v1.0.1."""
    old = pinned()
    if {path: row["sha256"] for path, row in pins["inputs"].items() if row["group"].endswith("P0")} != old:
        raise Finding("P0 drift")
    if len(old) != 33 or len(pins["frozen"]) != 2:
        raise Finding("P0 drift", "not 33 inputs and 2 inventories")
    for path, want in [*((path, row["sha256"]) for path, row in pins["inputs"].items()), *pins["frozen"].items()]:
        if sha256(read(path)).hexdigest() != want:
            raise Finding("changed input", path)


def check_types(rows: dict[str, str], reviewed: dict[str, str]) -> None:
    if rows.keys() != reviewed.keys():
        raise Finding("changed roots", sorted(rows.keys() ^ reviewed.keys()))
    for name, text in rows.items():
        if text != reviewed[name]:
            raise Finding("changed type", name)


def check_roots(roots: dict[str, dict], policy: Profile) -> None:
    if list(roots) != policy.roots and set(roots) != set(policy.roots):
        raise Finding("changed roots", sorted(roots))
    for name, row in roots.items():
        if extra := sorted(set(row["axioms"]) - set(STANDARD)):
            raise Finding("axiom", f"{extra} under {name}")


def statements(text: str) -> dict[str, str]:
    return dict(line.split("\t") for line in text.splitlines())


def lean(lib: Path, job: Path, name: str) -> None:
    """Compile one module of the packet, warnings as errors."""
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (job, lib))))
    with (job / f"{name}.log").open("wb") as log:
        code = subprocess.run([LEAN, "-j1", "-s65536", "-M6000", "-DwarningAsError=true", "-o", f"{name}.olean",
                               f"{name}.lean"], cwd=job, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
    if code:
        raise Finding("lean", (job / f"{name}.log").read_text(errors="replace")[:4000])


def proposal(out: Path, policy: Profile, listed: dict[str, str], graph: Graph) -> dict:
    """The pins that this build would have. Digests are those of the copies that were compiled."""
    old = pinned()
    inputs = {path_of(m): dict(group="blocked" if listed[m] == "blocked" else listed[m],
                               sha256=digest(out / "src" / (m.replace(".", "/") + ".lean"))) for m in graph}
    # Four inputs of v1.0.1 are not under this statement. They stay pinned.
    inputs |= {path: dict(group="P0", sha256=digest(ROOT / path)) for path in old.keys() - inputs.keys()}
    return dict(
        version=policy.version, status=policy.status, queue=policy.headlines,
        blocked=sorted(m for m, group in listed.items() if group == "blocked"), inputs=inputs,
        frozen={FROZEN + name: digest(ROOT / FROZEN / name) for name in ("b0_safe.inventory", "b0_bad.inventory")},
        audit={name: digest(out / name) for name in AUDITED})


def compare(out: Path, pins: dict, found: dict, policy: Profile) -> None:
    """The build against the checked-in review copies, the most specific reason first."""
    check_status(pins, policy)
    check_inputs(pins)
    imports = json.loads((out / "imports.json").read_text())
    check_roots(imports["roots"], policy)
    check_types(statements((out / "statements.tsv").read_text()),
                statements((HERE / "statements.tsv").read_text()))
    if found != pins:
        raise Finding("unsigned profile changed", "inspect proposal.json")
    for name in AUDITED:
        if digest(HERE / name) != digest(out / name):
            raise Finding("stale review copy", name)


def build(out: Path) -> None:
    policy, listed = profile((HERE / "profile.conf").read_text()), groups((HERE / "statement.modules").read_text())
    graph = closure(policy.statement)
    check_closure(graph, listed, policy)
    # `V11Cert` and `CanonicalQuote` are for the controls alone.
    library.build(out, LEAN, [policy.statement, "B0V1Inventory", "V11Cert", "CanonicalQuote"])
    for name in ("statement.modules", "profile.conf", "Inspect.lean", "Refusals.lean", "README.md"):
        shutil.copyfile(HERE / name, out / name)
    for name in ("Inspect", "Refusals"):
        lean(out / "lib", out, name)
    built = {m: sorted(deps) for m, deps in json.loads((out / "modules.json").read_text()).items()}
    if built != {m: sorted(deps) for m, deps in graph.items()}:
        raise Finding("import graph", "the sources and the compiled modules differ")
    roots = json.loads((out / "roots.json").read_text())
    for row in roots.values():
        row["axioms"], row["modules"] = sorted(row["axioms"]), sorted(row["modules"])
    write(out / "imports.json", dict(modules=built, roots=roots))
    types = json.loads((out / "types.json").read_text())
    (out / "statements.tsv").write_text("".join(f"{n}\t{' '.join(types[n].split())}\n" for n in sorted(types)))
    found = proposal(out, policy, listed, graph)
    write(out / "proposal.json", found)
    check_inputs(found)  # No source changed while it was being compiled.
    for name in (*AUDITED, "pins.json"):
        if not (HERE / name).is_file():
            raise Finding("no review copy", name)
    compare(out, json.loads((HERE / "pins.json").read_text()), found, policy)
    shutil.copyfile(HERE / "pins.json", out / "pins.json")
    packed = sorted([*AUDITED, "pins.json", "README.md"])
    (out / "SHA256SUMS").write_text("".join(f"{digest(out / name)}  {name}\n" for name in packed))
    print(f"{policy.version} matches its pins, {policy.status}. Blocked: {', '.join(found['blocked']) or 'nothing'}")
    print(f"{digest(out / 'SHA256SUMS')}  SHA256SUMS")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    output = Path(sys.argv[1]).resolve()
    output.mkdir(parents=True)
    try:
        build(output)
    except Finding as finding:
        raise SystemExit(f"refused, {finding}")
