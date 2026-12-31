"""Build the v1.1 library from repository sources, independent modules in parallel."""
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
FORMAL = HERE.parents[3]
F0 = HERE.parents[1]
SEM = FORMAL / "experimental/semantics"
# Earlier entries win. Every source is read from the working tree.
ROOTS = [HERE, F0 / "frontend/finite", F0 / "frontend/canonical", F0 / "frontend/loading",
         F0 / "frontend/semantics", F0 / "frontend/admission", F0 / "frontend/models",
         F0 / "frontend/modules", F0 / "frontend/census/integrated", F0, SEM,
         FORMAL / "experimental/scope", FORMAL / "experimental/f0029", FORMAL / "Surface",
         F0 / "frontend/statement_v11", F0 / "frontend/contract-design", F0 / "frontend/v11_past",
         F0 / "frontend/v11_past/fair_prefix", F0 / "frontend/v11_branch", F0 / "frontend/v11_branch/symbolic", F0 / "frontend/v11_prob", F0 / "frontend/v11_confined",
         F0 / "frontend/v11_recurrence", F0 / "frontend/v11_ranked_map", F0 / "frontend/v11_within_rank"]
IMPORT = re.compile(r"^import ([\w.]+)$", re.M)


DUE_GOALS = ("FairDeadlineOrigin", "FairDueSeal")
DUE_ROOTS = [HERE.parent / "v11_past" / name for name in (
    "fair_due", "deadline_origin", "deadline_graph", "deadline_ways", "deadline_cut",
    "deadline_replay", "due_seal")]


def locate(module: str, *, deadline: bool = False) -> Path | None:
    # The independent proof controls supply their own copies. Never make
    # scratch modules visible to ordinary builds or silently prefer a shadow.
    if deadline:
        paths = [root / (module.replace(".", "/") + ".lean") for root in ROOTS + DUE_ROOTS]
        found = [p for p in paths if p.exists() or p.is_symlink()]
        if not found:
            return None
        if len(found) != 1 or found[0].is_symlink() or not found[0].is_file():
            raise ValueError(f"ambiguous or invalid source for {module}: {found}")
        return found[0]
    for root in ROOTS:
        path = root / (module.replace(".", "/") + ".lean")
        if path.exists():
            return path
    return None


def closure(goals: list[str]) -> dict[str, list[str]]:
    """Map each needed repository module to its repository imports."""
    graph: dict[str, list[str]] = {}
    deadline = any(goal in DUE_GOALS for goal in goals)
    todo = list(goals)
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        path = locate(module, deadline=deadline)
        if path is None:
            raise ValueError(f"no source for {module}")
        graph[module] = [m for m in IMPORT.findall(path.read_text()) if locate(m, deadline=deadline)]
        todo.extend(graph[module])
    return graph


def build(out: Path, lean: Path, goals: list[str], jobs: int = 6) -> None:
    """Compile stale modules only. A module is stale if its text or an import changed since."""
    src, lib, logs = out / "src", out / "lib", out / "log"
    graph = closure(goals)
    deadline = any(goal in DUE_GOALS for goal in goals)
    done: dict[str, bool] = {}
    env = dict(os.environ, LEAN_PATH=str(lib))
    failed = threading.Event()

    def compiled(module: str) -> int:
        return (lib / (module.replace(".", "/") + ".olean")).stat().st_mtime_ns

    def compile_one(module: str) -> bool:
        rel = module.replace(".", "/")
        target, copy, log = lib / f"{rel}.olean", src / f"{rel}.lean", logs / f"{module}.log"
        text = locate(module, deadline=deadline).read_bytes()
        fresh = target.exists() and copy.exists() and copy.read_bytes() == text
        # An earlier build may have stopped between an import and this module, so compare times too.
        if fresh and not any(done[m] or compiled(m) > compiled(module) for m in graph[module]):
            return False
        for path in (target, copy, log):
            path.parent.mkdir(parents=True, exist_ok=True)
        target.unlink(missing_ok=True)
        copy.write_bytes(text)
        start = time.monotonic()
        with log.open("wb") as f:
            code = subprocess.run([lean, "-j2", "-s65536", "-M8000", "-DwarningAsError=true",
                                   "-o", target, copy], cwd=src, env=env, stdout=f,
                                  stderr=subprocess.STDOUT).returncode
        print(f"{module} {time.monotonic() - start:.1f}s", flush=True)
        if code:
            failed.set()
            print(log.read_text(errors="replace")[:6000], flush=True)
            raise SystemExit(f"{module} failed")
        return True

    with ThreadPoolExecutor(limited(jobs)) as pool:
        running = {}
        while len(done) < len(graph):
            for module, deps in graph.items():
                if module not in done and module not in running and all(d in done for d in deps):
                    running[module] = pool.submit(compile_one, module)
            finished, _ = wait(running.values(), return_when=FIRST_COMPLETED)
            for module in [m for m, f in running.items() if f in finished]:
                done[module] = running.pop(module).result()


if __name__ == "__main__":
    goals = sys.argv[3:]
    if os.environ.get("F0_V11_BUILD") == "1":
        from suite_files import require_unique, targets
        goals = targets("v11", goals)
        # Extend the full fair-history suite only, never a partial build.
        if "FairPastStatementV11" in goals:
            goals.extend(DUE_GOALS)
            require_unique(goals)
    build(Path(sys.argv[1]), Path(sys.argv[2]), goals)
