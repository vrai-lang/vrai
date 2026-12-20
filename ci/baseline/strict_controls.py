"""Controls for strict.py: every `# guard:` check, removed, must turn its own test red.

    strict_controls.py [strict|slice_blockers]

Each guard is either a `require(...)` call, which is replaced by `pass`, or an `if` test, which is
replaced by `False`. The mutated scorer is imported from a scratch directory ahead of this
one, and runs against the same tests. A guard is proven when the unmutated tree is green, and the mutated tree fails the
`test_guard_<name>` test that names it (and no guard is left without such a test).
"""

import ast
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MARK = re.compile(r"#\s*guard:\s*(\w+)")


def guards(source: str) -> dict[str, tuple[int, int, int, int | None]]:
    """name -> (first line, last line, column, test column when an `if`)."""
    lines = source.splitlines()
    found: dict[str, tuple[int, int, int, int | None]] = {}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Expr) or isinstance(node, ast.If):
            end = node.end_lineno if isinstance(node, ast.Expr) else node.test.end_lineno
            match = MARK.search(lines[end - 1])
            if match is None:
                continue
            assert match[1] not in found, f"guard {match[1]} is marked twice"
            if isinstance(node, ast.If):
                found[match[1]] = (node.test.lineno, end, node.test.col_offset, node.test.end_col_offset)
            else:
                found[match[1]] = (node.lineno, end, node.col_offset, None)
    return found


def mutate(source: str, span: tuple[int, int, int, int | None]) -> str:
    first, last, column, test_end = span
    lines = source.splitlines(keepends=True)
    if test_end is None:
        lines[first - 1:last] = [" " * column + "pass\n"]
    else:
        line = lines[first - 1]
        lines[first - 1] = line[:column] + "False" + line[test_end:]
    return "".join(lines)


RUNNER = """
import importlib, sys, unittest
sys.path.insert(0, sys.argv[1])
module = importlib.import_module(sys.argv[2])
assert module.__file__.startswith(sys.argv[1]), module.__file__
unittest.main(module="test_" + sys.argv[2], argv=["test", "-v"])
"""


def run_tests(scratch: Path, target: str) -> tuple[int, set[str]]:
    done = subprocess.run([sys.executable, "-B", "-c", RUNNER, str(scratch), target], cwd=HERE,
                          capture_output=True, text=True)
    failed = set(re.findall(r"^(test_\w+) \(.*\) \.\.\. (?:FAIL|ERROR)$", done.stderr, re.M))
    return done.returncode, failed


def main(target: str) -> int:
    source = (HERE / f"{target}.py").read_text()
    found = guards(source)
    sys.path.insert(0, str(HERE))
    tests = __import__(f"test_{target}")
    tested = set(tests.GUARDS) | set(getattr(tests, "EXTRA_GUARDS", ()))
    bad = 0
    with tempfile.TemporaryDirectory(prefix="strict-controls.") as tmp:
        work = Path(tmp).resolve()
        (work / f"{target}.py").write_text(source)
        code, failed = run_tests(work, target)
        print(f"unmutated: {'green' if code == 0 else 'RED ' + str(sorted(failed))}")
        if code:
            return 1
        for name, span in found.items():
            (work / f"{target}.py").write_text(mutate(source, span))
            code, failed = run_tests(work, target)
            wanted = {f"test_guard_{name}"}
            if name in getattr(tests, "LEGACY_GUARDS", ()):
                wanted.add(f"test_guard_legacy_{name}")
            verdict = "red" if wanted <= failed else f"NOT RED: {sorted(wanted - failed)}"
            print(f"guard removed: {name:26} {verdict} ({len(failed)} failing)")
            bad += not wanted <= failed
        (work / f"{target}.py").write_text(source)
        code, failed = run_tests(work, target)
        print(f"restored: {'green' if code == 0 else 'RED ' + str(sorted(failed))}")
        bad += code != 0
    missing = sorted(tested - set(found))
    if missing:
        print(f"tests name no marked guard: {missing}")
        bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "strict"))
