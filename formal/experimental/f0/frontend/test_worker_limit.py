"""JOBS is an upper limit for the workers of every script in formal/experimental/f0. `just hosted-test` in v11_sym."""
import ast
import os
import re
import runpy
import subprocess
import tempfile
import threading
import unittest
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from worker_limit import limited

HERE = Path(__file__).resolve().parent
F0 = HERE.parent
# Pools that do not ask: why, for each.
OTHERS = {
    "frontend/cli/check.py": "the CLI. ci/coverage_guard lists the files that it may read, and the helper is not among them",
    "frontend/v11_sym/native.py": "`link` gets the number from its callers, because the CLI is one of them",
    "frontend/v11_sym/general.py": "not on main yet. The branch that adds it changes its pool",
    "frontend/v11_sym/constraints.py": "#743 changes it, and comes first",
    "frontend/cli/justfile": "#743 changes it, and comes first",
}


def jobs(value: str | None) -> mock._patch_dict:
    environ = {k: v for k, v in os.environ.items() if k != "JOBS"}
    return mock.patch.dict(os.environ, environ | ({} if value is None else {"JOBS": value}), clear=True)


class Count:
    """How many workers are busy at once, at most. Each waits until `together` are, and then a moment for one too many."""

    def __init__(self, together: int) -> None:
        self.together, self.over = together, threading.Event()
        self.barrier = threading.Barrier(together, timeout=20)
        self.lock, self.busy, self.most, self.calls = threading.Lock(), 0, 0, 0

    def work(self) -> None:
        with self.lock:
            self.busy, self.calls = self.busy + 1, self.calls + 1
            self.most = max(self.most, self.busy)
            if self.busy > self.together:
                self.over.set()
        self.barrier.wait()
        self.over.wait(0.1)
        with self.lock:
            self.busy -= 1


def compiler(count: Count) -> Callable[..., subprocess.CompletedProcess]:
    """In the place of `subprocess.run`: a compiler that writes what it is asked for and counts itself."""
    def run(command: list[object], cwd: Path | None = None, **_: object) -> subprocess.CompletedProcess:
        words = [str(x) for x in command]
        flag = next((x for x in ("-o", "-c") if x in words[:-1]), None)
        if flag and not words[words.index(flag) + 1].startswith("-"):
            Path(cwd or ".", words[words.index(flag) + 1]).touch()
        if any(x.endswith(".lean") for x in words):
            count.work()
        return subprocess.CompletedProcess(command, 0)
    return run


class Limit(unittest.TestCase):
    def test_jobs_lowers_a_number_and_never_raises_it(self) -> None:
        for value, most in ((None, 6), ("2", 2), ("1", 1), ("6", 6), ("64", 6)):
            with self.subTest(value=value), jobs(value):
                self.assertEqual(limited(6), most)

    def test_what_is_no_number_of_workers_is_refused(self) -> None:
        for value in ("", "0", "-1", "two", "1.5"):
            with self.subTest(value=value), jobs(value), self.assertRaises(SystemExit):
                limited(6)

    def test_a_pool_inside_a_pool_adds_no_worker(self) -> None:
        def outer(count: Count) -> None:
            with ThreadPoolExecutor(limited(4)) as inner:
                list(inner.map(lambda _: count.work(), range(4)))

        for value, busy in (("2", 2), (None, 16)):
            count = Count(busy)
            with self.subTest(value=value), jobs(value), ThreadPoolExecutor(limited(4)) as pool:
                list(pool.map(lambda _: outer(count), range(4)))
            self.assertEqual((count.calls, count.most), (16, busy))


class Scripts(unittest.TestCase):
    def test_every_pool_asks_for_its_number(self) -> None:
        pools = 0
        for path in sorted(F0.rglob("*.py")):
            name = path.relative_to(F0).as_posix()
            if name in OTHERS or path.name.startswith("test_"):
                continue
            for call in ast.walk(ast.parse(path.read_text())):
                if not isinstance(call, ast.Call) or not ast.unparse(call.func).endswith(("PoolExecutor", "Pool")):
                    continue
                pools += 1
                size = [*call.args, *(k.value for k in call.keywords if k.arg == "max_workers")][:1]
                asks = [x for x in size if isinstance(x, ast.Call) and ast.unparse(x.func) == "limited"]
                one = [x for x in size if isinstance(x, ast.Constant) and x.value == 1]
                self.assertTrue(asks or one, f"{name}:{call.lineno} starts workers without `limited`")
        self.assertGreater(pools, 40)

    def test_every_cargo_build_has_a_number_of_jobs(self) -> None:
        """Cargo takes one for each processor if nobody says how many."""
        builds = 0
        for path in sorted([*F0.rglob("*.py"), *F0.rglob("justfile")]):
            name = path.relative_to(F0).as_posix()
            if name in OTHERS or path.name.startswith("test_"):
                continue
            for line in path.read_text().splitlines():
                if re.search(r'^[^#]*\bcargo\b[ ",+.\d]*(build|test|run)\b', line):
                    builds += 1
                    self.assertRegex(line, r'"--jobs", jobs|\${JOBS:\+--jobs "\$JOBS"}', name)
        self.assertGreater(builds, 3)

    def test_the_callers_of_link_ask_for_its_number(self) -> None:
        for name in ("v11_sym/native.py", "v11_progress/check.py"):
            calls = [x for x in ast.walk(ast.parse((HERE / name).read_text()))
                     if isinstance(x, ast.Call) and ast.unparse(x.func) == "link"]
            self.assertEqual(len(calls), 1, name)
            self.assertIn("['limited'](", ast.unparse(calls[0].args[5]), name)

    def counted(self, value: str | None, busy: int, run: Callable[[Path, Count], None]) -> None:
        count = Count(busy)
        with tempfile.TemporaryDirectory() as holder, jobs(value):
            run(Path(holder).resolve(), count)
        self.assertEqual((count.calls % busy, count.most), (0, busy))
        self.assertGreater(count.calls, 2)

    def modules(self, at: Path, count: int) -> list[str]:
        at.mkdir(parents=True)
        names = [f"Alone{i}" for i in range(count)]
        for name in names:
            (at / f"{name}.lean").write_text("")
        return names

    def test_the_library_is_built_by_so_many_processes(self) -> None:
        def run(d: Path, count: Count) -> None:
            v11 = runpy.run_path(str(HERE / "v11/build.py"))
            names = self.modules(d / "given", 12)
            world = v11["build"].__globals__
            fake = SimpleNamespace(run=compiler(count), STDOUT=subprocess.STDOUT)
            with mock.patch.dict(world, ROOTS=[d / "given"], subprocess=fake), mock.patch("builtins.print"):
                v11["build"](d / "out", d / "lean", names)

        self.counted("2", 2, run)
        self.counted(None, 6, run)

    def test_the_writer_is_compiled_by_so_many_processes(self) -> None:
        def run(d: Path, count: Count) -> None:
            native = runpy.run_path(str(HERE / "v11_sym/native.py"))
            names = self.modules(d / "build/src", 15)  # and the main module
            closed = {"ROOTS": [], "closure": lambda goals: names, "limited": limited}
            fake = SimpleNamespace(run=compiler(count), DEVNULL=subprocess.DEVNULL)
            with mock.patch.dict(native["native"].__globals__, subprocess=fake, runpy=SimpleNamespace(run_path=lambda _: closed)):
                native["native"](d / "build", d / "out", d / "lean")

        self.counted("2", 2, run)
        self.counted(None, 8, run)

    def test_so_many_tasks_run_side_by_side(self) -> None:
        def run(d: Path, count: Count) -> None:
            tasks = runpy.run_path(str(HERE / "v11/prove.py"))["Tasks"](8)
            for i in range(16):
                tasks.add(str(i), [], lambda: count.work() is None)
            tasks.run()

        self.counted("2", 2, run)
        self.counted(None, 8, run)


if __name__ == "__main__":
    unittest.main()
