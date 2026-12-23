"""Ask the Rust engine for a model's reachable states or for its counterexample.

Both answers are untrusted hints. `spock check --certificate` writes the reachable states of a
model that refines another one, so `states` runs it on a scratch copy of the specification in
which the model refines a specification with a single state. The copy also drops the settings
that v1.1 states as excluded from the claim, symmetry among them, so that the engine explores
every state. State constraints become part of `init` and `next` there, because the engine writes
no states for a model that sets them. The proof is about the corpus file: it reads neither the
copy nor its verdict.
"""
import re
import shutil
import subprocess
from pathlib import Path

LIMIT = 2000  # the most states that a closure may replay. The engine stops at one more.
TOP = """struct State { on: Bool }
impl State {
    action init() -> State { State { on: true } }
    action next(self) -> State { self }
}
spec main {
    init = State::init;
    next = State::next;
}
"""
EXCLUDED = ("symmetry", "properties", "step_properties", "fairness", "refines", "view", "expect")


def once(pattern: str, text: str) -> re.Match[str]:
    found = list(re.finditer(pattern, text, re.S | re.M))
    if len(found) != 1:
        raise ValueError(f"{len(found)} matches for {pattern}")
    return found[0]


def settings(text: str, kind: str, name: str, whole: bool = False) -> str:
    """A `model` or `spec` block, without its excluded settings unless `whole`."""
    body = once(rf"^{kind} {name} \{{(?:[^\n]*\}}$|.*?^\}})", text).group(0)
    if not whole and "\n" not in body:  # a block on one line
        body = body.replace("{ ", "{\n", 1).replace("; ", ";\n")
    for key in () if whole else EXCLUDED:
        body = re.sub(rf"^\s*{key} = .*?;[^\n]*\n", "", body, flags=re.S | re.M)
    return body


def scratch(source: Path, model: str, out: Path) -> Path:
    """A copy of the specification whose model refines `v11_top::main` and nothing else."""
    if not re.fullmatch(r"\w+", model):
        raise ValueError(model)
    shutil.copytree(source.parent, out)
    (out / "v11_top.spock").write_text(TOP)
    text = source.read_text()
    body = settings(text, "model", model)
    shared = re.search(r"^\s*spec = (\w+);", body, re.M)
    behavior = settings(text, "spec", shared.group(1)) if shared else body
    owner = once(r"^\s*init = (\w+)::", behavior).group(1)
    actions = ""
    limits = re.search(r"^\s*constraints = \[(.*?)\];[^\n]*\n", body, re.S | re.M)
    if limits:
        kept = body.replace(limits.group(0), "")
        names = re.findall(rf"{owner}::(\w+)", limits.group(1))
        admit = "".join(f"require s.{name}(); " for name in names)
        run = {k: once(rf"^\s*{k} = {owner}::(\w+);", behavior).group(1) for k in ("init", "next")}
        actions = (f"    action v11_init() -> {owner} {{ let s = {owner}::{run['init']}(); {admit}s }}\n"
                   f"    action v11_next(self) -> {owner} {{ let s = self.{run['next']}(); {admit}s }}\n")
        for k, name in run.items():
            behavior, kept = (re.sub(rf"^(\s*{k} = {owner}::){name};", rf"\1v11_{k};", x, flags=re.M)
                              for x in (behavior, kept))
        # A state whose successors are all excluded is no deadlock. Lean judges deadlock itself.
        kept = re.sub(r"^\s*deadlock = \w+;[^\n]*\n", "", kept, flags=re.M)
        behavior = re.sub(r"^\s*deadlock = \w+;[^\n]*\n", "", behavior, flags=re.M)
        body = f"{kept[:-1]}    deadlock = false;\n}}"
    text = text.replace(settings(text, "model", model, whole=True),
                        f"{body[:-1]}    refines = [v11_top::main via {owner}::v11_top];\n}}")
    if shared:
        text = text.replace(settings(text, "spec", shared.group(1), whole=True), behavior)
    head = next(re.finditer(rf"^impl {owner} \{{\n", text, re.M))
    text = (text[:head.end()] + "    fn v11_top(self) -> v11_top::State { "
            "v11_top::State { on: true } }\n" + actions + text[head.end():])
    at = next(re.finditer(r"^(use|const|type|struct|fn|impl)\b", text, re.M)).start()
    path = out / source.name
    path.write_text(text[:at] + "use v11_top;\n" + text[at:])
    return path


def states(spock: Path, source: Path, model: str, out: Path) -> str:
    """Write `out/engine.json`. Returns why there is none, or an empty string."""
    path = scratch(source, model, out / "spec")
    run = subprocess.run(
        [spock, "check", "--no-cache", "--no-config", "--workers", "2", "--max-distinct",
         str(LIMIT), "--model", model, "--certificate", out / "engine.json", path],
        capture_output=True, text=True, timeout=300)
    (out / "engine.log").write_text(run.stdout + run.stderr)
    shutil.rmtree(out / "spec")
    if (out / "engine.json").exists():
        return ""
    found = re.search(r"stopped after \d+ distinct states", run.stdout + run.stderr)
    return found.group(0) if found else "the engine wrote no state set"


def report(spock: Path, source: Path, model: str, out: Path) -> None:
    """Write `out/report.json`, the engine's own report on the corpus file."""
    run = subprocess.run([spock, "check", "--no-cache", "--no-config", "--json", "--model", model,
                          source], capture_output=True, text=True, timeout=300)
    (out / "report.json").write_text(run.stdout)
