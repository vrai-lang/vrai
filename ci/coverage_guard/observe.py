"""Runs the production checker unchanged and writes down what it did.

The binary starts `python3 -I -B .../cli/check.py`. guard.py puts a `python3` first on PATH that runs this file with the
same arguments. It loads that very checker, passes on its input and output, and records every process with its limits and
the Lean that each job had to prove. A name that is not there any more is an error, so the guard cannot go blind.

COVERAGE_GUARD_SEED plants the fault that the guard has to find: one budget that depends on what the model is called, where
it is, or how it is written. COVERAGE_GUARD_TABLES plants lookups in tables that have a row for each model.
"""
from hashlib import sha256
import importlib.util
import inspect
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from types import ModuleType

# What a job holds that is the same for all models, or is an input.
FIXED = {"Propose.lean", "Audit.lean"}
CERTIFICATES = ("sym.json", "rank.json")
# How a process is started is no budget. Any other argument of `limited` is one, also one that is added later.
PLUMBING = {"cmd", "log", "cwd", "env"}


def load(path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location("coverage_guard_checker", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"coverage guard: no checker at {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def identity(request: dict) -> dict[str, str]:
    """The three things that a shortcut could know a model by."""
    entry = request["graph"]["files"][0]
    return dict(name=request["model"], path=entry["path"],
                text=sha256(json.dumps(entry["ast"], sort_keys=True).encode()).hexdigest())


def watch(checker: ModuleType, library: Path, processes: list[dict], jobs: list[dict]) -> None:
    limited, prove = checker.limited, checker.prove
    shape = inspect.signature(limited)

    def recorded(*args: object, **kwargs: object) -> object:
        given = shape.bind(*args, **kwargs)
        given.apply_defaults()
        asked = given.arguments
        if library not in Path(asked["cwd"]).resolve().parents:
            program, *rest = map(str, asked["cmd"])
            processes.append(dict(command=[Path(program).name, *rest],
                                  limits={k: v for k, v in asked.items() if k not in PLUMBING}))
        return limited(*args, **kwargs)

    def proved(lean: Path, lib: Path, job: Path, *rest: object) -> object:
        try:
            return prove(lean, lib, job, *rest)
        finally:
            jobs.append(dict(
                route=json.loads((job / "plan.json").read_bytes())["route"],
                obligations={p.name: p.read_text() for p in sorted(job.glob("*.lean")) if p.name not in FIXED},
                certificates={name: (job / name).read_text() for name in CERTIFICATES if (job / name).exists()}))

    checker.limited, checker.prove = recorded, proved


def plant(checker: ModuleType, request: dict, seed: dict[str, str]) -> None:
    if all(identity(request)[key] == value for key, value in seed.items()):
        checker.JOB_SECONDS += 1


def consult(tables: list[Path]) -> None:
    """Read each as a lookup would: the first in a process of its own that knows it by a relative path."""
    first, *others = tables
    subprocess.run(["cat", first.name], cwd=first.parent, stdout=subprocess.DEVNULL, check=True)
    for table in others:
        table.read_bytes()


def recorded(checker: ModuleType, request: dict, processes: list[dict], jobs: list[dict]) -> dict:
    """What guard.py compares. An attempt as a whole has a limit that no process is given, so it is read here."""
    # The engine's answer has the states, so only what it is about is kept. A digest or a file of the source is no setting.
    said = request.get("engine")
    return dict(identity=identity(request), engine=sorted(said) if isinstance(said, dict) else said, attempt=checker.ATTEMPT_SECONDS,
                settings={k: v for k, v in request.items() if k not in ("graph", "engine", "model")}, processes=processes, jobs=jobs)


def main() -> None:
    script = Path(sys.argv[-1])
    if script.name != "check.py":
        raise SystemExit(f"coverage guard: unexpected script {script}")
    raw = sys.stdin.buffer.read()
    request = json.loads(raw)
    checker = load(script)
    processes: list[dict] = []
    jobs: list[dict] = []
    watch(checker, (Path.home() / ".cache/spock-source").resolve(), processes, jobs)
    if seed := os.environ.get("COVERAGE_GUARD_SEED"):
        plant(checker, request, json.loads(seed))
    if tables := os.environ.get("COVERAGE_GUARD_TABLES"):
        consult([Path(table) for table in json.loads(tables)])
    sys.stdin = io.TextIOWrapper(io.BytesIO(raw))
    checker.main()
    # The jobs run some processes side by side, so their order says nothing.
    processes.sort(key=lambda p: json.dumps(p, sort_keys=True))
    Path(os.environ["COVERAGE_GUARD_RECORD"]).write_text(json.dumps(recorded(checker, request, processes, jobs)))


if __name__ == "__main__":
    main()
