#!/usr/bin/env python3
"""Same seed, same run: drives the write-behind cache from Rust (`spock_trace::drive`) and from
the `drive` of each spock-trace package here (Python, TypeScript, Ruby) with SPOCK_DRIVE_DUMP
set, and checks that every seed's trace is the same in all four (the same inputs, refusals and
observations). Run from anywhere, with SPOCK_BIN set to a spock build, CARGO to how to run
cargo, and the npm package built (`npm ci && npm run build` in npm/spock-trace).
Both models require the full sweep of seeds 0 through 99. Leave SPOCK_DRIVE_SEED unset.

    SPOCK_BIN=target/release/spock python3 plugins/crosscheck.py
"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
# How to run cargo, as `cargo +1.100.1`.
CARGO = os.environ.get("CARGO", "cargo").split()

PYTEST = ["python3", "-m", "pytest", "-q", "-p", "no:cacheprovider", "tests/test_drive.py"]
NODE = ["node", "--test", "--test-name-pattern"]
RUBY = ["ruby", "-Ilib", "-Itest", "test/drive_test.rb"]

# One conforming drive per model and language, picked by test name.
TESTS = {
    "background": {
        "rust": [*CARGO, "test", "-q", "-p", "spock_trace", "--test", "drive_cache",
                 "write_backs_on_its_own_match_hidden_steps"],
        "python": [*PYTEST, "-k", "write_backs_on_its_own"],
        "typescript": [*NODE, "on its own", "tests/drive.test.mjs"],
        "ruby": [*RUBY, "-n", "test_write_backs_on_its_own_match_hidden_steps"],
    },
    "hook": {
        "rust": [*CARGO, "test", "-q", "-p", "spock_trace", "--test", "drive_cache",
                 "write_backs_on_flush_match_the_hook"],
        "python": [*PYTEST, "-k", "on_flush"],
        "typescript": [*NODE, "on flush", "tests/drive.test.mjs"],
        "ruby": [*RUBY, "-n", "test_write_backs_on_flush_match_the_hook"],
    },
}
CWD = {"rust": ROOT, "python": HERE / "pypi/spock-trace", "typescript": HERE / "npm/spock-trace",
       "ruby": HERE / "rubygems/spock-trace"}
SEEDS = tuple(f"{seed}.jsonl" for seed in range(100))


def unique_map(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate map key {key}")
        result[key] = value
    return result


def plain(value):
    """Rust's generated types write a map as [[k, v], ..] and Some(v) as {"Some": v}; the
    other adapters write objects and bare values. Both read the same to spock trace."""
    if isinstance(value, list):
        if all(isinstance(p, list) and len(p) == 2 for p in value):
            return unique_map((json.dumps(plain(k), sort_keys=True, allow_nan=False), plain(v))
                              for k, v in value)
        return [plain(item) for item in value]
    if isinstance(value, dict):
        if set(value) == {"Some"}:
            return plain(value["Some"])
        return {json.dumps(k): plain(v) for k, v in value.items()}
    if value == "None":
        return None
    return value


def read_trace(path: Path) -> list[str]:
    label = f"{path.parent.name}/{path.name}"
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"{label}: expected a regular file")
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines:
        raise ValueError(f"{label}: empty trace")
    trace = []
    for number, line in enumerate(lines, 1):
        try:
            event = json.loads(line, object_pairs_hook=unique_map)
            # Only observations use the generated map and option encodings.
            # In particular, an empty argument list is never an empty map.
            if isinstance(event, dict) and "state" in event:
                event["state"] = plain(event["state"])
            # Compare JSON so Python's False == 0 cannot hide type drift.
            trace.append(json.dumps(event, sort_keys=True, allow_nan=False))
        except ValueError as error:
            raise ValueError(f"{label}:{number}: {error}") from error
    return trace


def compare_dumps(root: Path) -> None:
    """Check one model's four dump directories without running any adapters."""
    expected = set(SEEDS)
    for lang in CWD:
        actual = {path.name for path in (root / lang).iterdir()}
        if actual != expected:
            raise ValueError(f"{lang}: missing {sorted(expected - actual)}, "
                             f"extra {sorted(actual - expected)}")
    for seed in SEEDS:
        rust = read_trace(root / "rust" / seed)
        for lang in CWD:
            if lang != "rust" and read_trace(root / lang / seed) != rust:
                raise ValueError(f"{lang}/{seed}: trace differs from rust")


def main():
    spock = os.environ.get("SPOCK_BIN")
    if not spock:
        sys.exit("set SPOCK_BIN")
    env = dict(os.environ, SPOCK_BIN=str(Path(spock).resolve()),
               PYTHONPATH=str(HERE / "pypi/spock-trace/src"))
    failed = False
    for model, commands in TESTS.items():
        with tempfile.TemporaryDirectory() as tmp:
            for lang, command in commands.items():
                run_env = dict(env, SPOCK_DRIVE_DUMP=str(Path(tmp) / lang))
                done = subprocess.run(command, cwd=CWD[lang], env=run_env,
                                      capture_output=True, text=True)
                if done.returncode != 0:
                    print(done.stdout[-2000:], done.stderr[-2000:])
                    sys.exit(f"{model}: {lang} failed")
            try:
                compare_dumps(Path(tmp))
            except (OSError, ValueError) as error:
                failed = True
                print(f"{model}: {error}")
            else:
                print(f"{model}: {len(SEEDS)} seeds, {len(CWD)} languages")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
