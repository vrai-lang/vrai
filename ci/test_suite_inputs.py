"""A suite's passing record must be keyed on everything its jobs build from.

A suite with a record is skipped when the files its key covers have not changed, so a file the
jobs read but the key leaves out lets an old pass stand for new code. ci/filters_check.py covers
workflows, actions and Lake packages. This derives more of what each job reads from the job
itself: the local actions it uses, the repository files its scripts and recipes name (and those
they name in turn), and for a cargo build the workspace files and the sources of every crate the
built package depends on. It cannot see a path a program computes, so those stay listed by hand.

Known limits: each could leave an input out of a key without failing here.

- `just` is followed only in the form `just recipe` or `just -f file recipe`, one recipe at a time.
- Only shell and Python scripts are followed, and only shell scripts for which spock-bins program
  a job runs.
- A composite action's `with:` values, `${{ github.action_path }}` and paths taken from `env:`.
- Dependencies declared in a `[target.'cfg(..)']` table or changed by `[patch]`.
- A file that library code opens while running, and anything after the first `#[cfg(test)]` in a
  source of a build that runs no tests.
- Lake packages that only a script, recipe or action builds, and files inside a submodule.
"""

import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

from filters_check import parse_filters
import memo
from test_workflow_env import workflows

ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "ci/coverage_guard"))
import guard

GATE = ".github/workflows/gate.yml"
STRICT = ".github/workflows/strict-acceptance.yml"
VERDICTS = ".github/workflows/verdicts.yml"
COVERAGE = ".github/workflows/coverage-guard.yml"

# Derived paths that do not decide a suite's result, by prefix, each with the reason.
ELABDIFF_OTHER = "named by elabdiff.py subcommands that the verdicts job does not run"
NOT_INPUTS = {
    "*": {"specs.txt": "the jobs write it before they read it; a stray copy is tracked",
          "spock/crates/spock/src/source_certificate.rs": "compiled only with a feature no record's job enables"},
    "spock": {"formal/experimental/f0/": "read only by source_certificate.rs, behind that feature",
              "formal/experimental/deadlock/halt.spock": "read by an #[ignore] test"},
    "verdicts": {path: ELABDIFF_OTHER for path in (
        "ci/effects/", "ci/elab_slow.txt", "ci/fair/", "ci/live/", "ci/overflow/",
        "ci/props.py", "ci/props_expected.txt", "ci/vacuous/")},
    "invocation-cover": {".github/workflows/experimental-translator.yml":
                         "provenance.py only compares a recorded path with this string"},
    "spock-perf": {"spock/crates/spock/src/certified_": "certification code that the timed commands do not run"},
    # The freeze runs its recipes and scripts from the base commit: a change to them on the
    # head is not what runs.
    "spec-freeze": {"justfile": "run from BASE", "ci/spec_freeze": "run from BASE",
                    ".github/workflows/gate.yml": "only calls the workflow"},
    "strict-acceptance": {
        "research/translation-gaps/inventory.jsonl": "read only when inventory.py writes a snapshot",
        "formal/experimental/f0/": "read only by source_certificate.rs, which the build leaves out"},
}
SPOCK_BINS = "./.github/actions/spock-bins"
# How a job names each program spock-bins builds, and the build that program comes from.
BINARIES = (
    (r"release/spock(?![\w/-])", "cargo build --bin spock"),
    (r"\bast_dump\b", "cargo build -p spock_types --example ast_dump"),
    (r"\bir_dump\b", "cargo build -p spock_types --example ir_dump"),
    (r"\bwalk_dump\b", "cargo build -p spock_engine --example walk_dump"),
)


@functools.lru_cache
def tracked() -> frozenset[str]:
    out = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    return frozenset(p for p in out.decode().split("\0") if p)


def code(text: str) -> str:
    """The text without whole-line comments, which name files nothing opens."""
    return "\n".join(line for line in text.splitlines() if not line.lstrip().startswith(("#", "//")))


def named_files(text: str, bases: list[str]) -> set[str]:
    """The tracked files the text names, relative to any of the directories it could run in."""
    found = set()
    for token in re.findall(r"[A-Za-z0-9_.*/-]*[A-Za-z0-9_*]\.[A-Za-z0-9]+|[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)+", code(text)):
        token = token.lstrip("/")
        for base in bases:
            path = os.path.normpath(os.path.join(base, token))
            if path in tracked():
                found.add(path)
    return found


@functools.lru_cache
def manifests() -> dict[str, tuple[str, dict]]:
    """Package name to its directory and parsed manifest: the spock workspace's crates, and any
    package elsewhere that one of them depends on by path."""
    shared = {}
    if "spock/Cargo.toml" in tracked():
        root = tomllib.loads((ROOT / "spock/Cargo.toml").read_text())
        shared = root.get("workspace", {}).get("dependencies", {})
    found = {}
    pending = [os.path.dirname(p) for p in sorted(tracked())
               if re.fullmatch(r"spock/crates/[^/]+/Cargo\.toml", p)]
    seen = set()
    while pending:
        folder = pending.pop()
        if folder in seen or f"{folder}/Cargo.toml" not in tracked():
            continue
        seen.add(folder)
        data = tomllib.loads((ROOT / folder / "Cargo.toml").read_text())
        found[data["package"]["name"]] = (folder, data)
        for section in ("dependencies", "build-dependencies", "dev-dependencies"):
            for name, spec in data.get(section, {}).items():
                base = folder
                if isinstance(spec, dict) and spec.get("workspace"):
                    base, spec = "spock", shared.get(name)
                if isinstance(spec, dict) and "path" in spec:
                    pending.append(os.path.normpath(os.path.join(base, spec["path"])))
    return found


def dependencies(manifest: dict, sections: tuple[str, ...]) -> set[str]:
    names = set()
    for section in sections:
        for name, spec in manifest.get(section, {}).items():
            name = spec.get("package", name) if isinstance(spec, dict) else name
            if name in manifests():
                names.add(name)
    return names


def closure(package: str, dev: bool) -> set[str]:
    first = ("dependencies", "build-dependencies") + (("dev-dependencies",) if dev else ())
    seen, pending = {package}, list(dependencies(manifests()[package][1], first))
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending += dependencies(manifests()[name][1], ("dependencies", "build-dependencies"))
    return seen


def cargo_inputs(command: str) -> set[str]:
    """What one cargo or forge build, test or run of the spock workspace reads."""
    found = {p for p in tracked() if p in ("spock/Cargo.toml", "spock/Cargo.lock", "spock/rust-toolchain.toml")
             or p.startswith(("spock/.cargo/", ".cargo/"))
             or re.fullmatch(r"spock/crates/[^/]+/Cargo\.toml", p)}
    words = command.split()
    packages = {words[i + 1] for i, word in enumerate(words[:-1]) if word == "-p"}
    packages |= {"spock-cli" for i, word in enumerate(words[:-1]) if word == "--bin" and words[i + 1] == "spock"}
    testing = "test" in words
    # A selection the script computes, such as $CORE_ARGS, can reach any crate.
    if not packages or any(word.startswith("$") for word in words):
        packages = set(manifests())
    examples = {words[i + 1] for i, word in enumerate(words[:-1]) if word == "--example"}
    built = ("src/", "tests/", "examples/", "benches/") if testing else ("src/", "examples/") if examples else ("src/",)
    for package in packages & set(manifests()):
        folder, manifest = manifests()[package]
        for name in closure(package, testing or bool(examples)):
            inner, data = manifests()[name]
            script = data["package"].get("build", "build.rs")
            script = os.path.normpath(f"{inner}/{script}") if isinstance(script, str) else None
            sources = {p for p in tracked() if p == script
                       or p.startswith(tuple(f"{inner}/{part}" for part in built))}
            found |= sources | {f"{inner}/Cargo.toml"}
            for source in sources:
                found |= rust_reads(source, inner, testing, source == script)
        for target in manifest.get("example", []):
            if "path" in target and (testing or target["name"] in examples):
                found.add(os.path.normpath(os.path.join(folder, target["path"])))
    return found


@functools.lru_cache
def rust_reads(source: str, crate: str, testing: bool, script: bool) -> frozenset[str]:
    """The files a Rust source reads.

    `include_str!` and `include_bytes!` name a file next to the source, which may lie outside the
    crate's sources. A build script runs from the crate's directory and opens what its strings
    name. Anything else counts only outside spock/, which the suites' own lists cover, and in a
    plain build only on a line that includes it outside test code."""
    if not source.endswith(".rs") or (not testing and not script and source.endswith("/tests.rs")):
        return frozenset()
    text = (ROOT / source).read_text(errors="replace")
    if not testing and not script:
        text = text.split("#[cfg(test)]")[0]
    lines = [line for line in text.splitlines() if not line.lstrip().startswith("//")]
    found = {os.path.normpath(os.path.join(os.path.dirname(source), literal))
             for literal in re.findall(r'\binclude_(?:str|bytes)!\s*\(\s*"([^"\n]+)"', "\n".join(lines))}
    for line in lines:
        if script:
            for literal in re.findall(r'"(?:cargo::?rerun-if-changed=)?([^"\n{}]+)"', line):
                found.add(os.path.normpath(os.path.join(crate, literal)))
        if testing or script or "include_" in line:
            for literal in re.findall(r'"([^"\n]*\.\./[^"\n]*)"', line):
                paths = {os.path.normpath(os.path.join(base, literal.lstrip("/")))
                         for base in (os.path.dirname(source), crate)}
                found |= {p for p in paths if not p.startswith("spock/")}
    return frozenset(found & tracked())


def recipe_text(justfile: str, recipe: str, seen: set[str]) -> str:
    """A recipe's lines and those of the recipes it depends on."""
    if recipe in seen:
        return ""
    seen.add(recipe)
    lines = (ROOT / justfile).read_text().splitlines()
    for index, line in enumerate(lines):
        match = re.match(rf"@?{re.escape(recipe)}(?:\s+[^:]*)?:(?!=)(.*)$", line)
        if match:
            body = []
            for inner in lines[index + 1:]:
                if inner and not inner[0].isspace():
                    break
                body.append(inner)
            for dependency in re.findall(r"[A-Za-z][\w-]*", match[1]):
                body.append(recipe_text(justfile, dependency, seen))
            return "\n".join(body)
    return ""


def script_inputs(text: str, directory: str, seen: set[str]) -> set[str]:
    """What a step's or script's text reads, followed into the scripts it names."""
    text = code(text).replace("\\\n", " ")
    bases = [directory, ""]
    bases += [os.path.normpath(os.path.join(directory, d)) for d in re.findall(r"\bcd ([A-Za-z][\w./-]*)", text)]
    found = named_files(text, bases)
    for command in re.findall(r"\b(?:cargo|forge)(?: \+[\w.]+)? (?:build|test|run|clippy)\b[^\n;|&()]*", text):
        if "spock-sym" not in text:
            found |= cargo_inputs(command)
    for explicit, recipe in re.findall(r"\bjust (?:(?:-f|--justfile) (\S+) )?([a-z][\w-]*)", text):
        for base in bases:
            parts = [p for p in base.split("/") if p not in ("", ".")]
            candidates = [explicit] if explicit else ["/".join([*parts[:n], "justfile"]) for n in range(len(parts), -1, -1)]
            justfile = next((c for c in candidates if c in tracked() and recipe_text(c, recipe, set())), None)
            if justfile:
                found.add(justfile)
                found |= script_inputs(recipe_text(justfile, recipe, set()), os.path.dirname(justfile), seen)
                break
    for path in list(found):
        if path not in seen and path.endswith((".sh", ".py")):
            seen.add(path)
            body = (ROOT / path).read_text()
            folder = os.path.dirname(path)
            if path.endswith(".py"):
                for module in re.findall(r"(?m)^\s*(?:from|import) (\w+)", body):
                    if f"{folder}/{module}.py" in tracked():
                        found.add(f"{folder}/{module}.py")
                        body += f"\n{folder}/{module}.py"
                # Only string literals open files; prose in docstrings does not.
                body = "\n".join("".join(m) for m in re.findall(r"\"([^\"\n]+)\"|'([^'\n]+)'", body))
            found |= script_inputs(re.sub(r"\$\{?\w+\}?/", "", body), folder, seen)
    return found


def dispatch_or_full_only(condition: str) -> bool:
    """Steps a recording gate run never takes."""
    return "||" not in condition and ("== 'workflow_dispatch'" in condition or re.search(r"(?<!!)\binputs\.full\b(?! *[!=])", condition) is not None)


def spock_bins_inputs(used_by: str) -> set[str]:
    """spock-bins builds every program; a suite's result turns only on those it runs. A build
    break in other sources still fails `spock`, which is keyed on all of spock/."""
    found = {".github/actions/spock-bins/action.yml", ".github/actions/forge/action.yml",
             ".github/actions/forge-save/action.yml", "tools/spock/ir_dump.rs",
             "tools/spock/walk_dump.rs"}
    builds = [build for name, build in BINARIES if re.search(name, used_by)]
    for build in builds or [build for _, build in BINARIES]:
        found |= cargo_inputs(build)
    return found


def step_inputs(steps: list[dict], directory: str, seen: set[str]) -> set[str]:
    found = set()
    for step in steps:
        if dispatch_or_full_only(str(step.get("if", ""))):
            continue
        uses = step.get("uses", "")
        if uses.startswith("./") and uses != SPOCK_BINS:
            path = f"{uses[2:]}/action.yml"
            found.add(path)
            found |= step_inputs(action(path)["runs"]["steps"], "", seen)
        if "run" in step:
            found |= script_inputs(step["run"], step.get("working-directory", directory).removeprefix("./"), seen)
    return found


@functools.lru_cache
def action(path: str) -> dict:
    out = subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e",
                                   "puts JSON.generate(YAML.safe_load(File.read(ARGV[0])))", path], cwd=ROOT)
    return json.loads(out)


def job_inputs(path: str, gate: bool = True) -> set[str]:
    """What the jobs of one workflow read; `gate` says whether gate.yml is the caller."""
    workflow = workflows()[path]
    found, seen, runs, spock_bins = {path}, set(), [], False
    for name, job in workflow["jobs"].items():
        condition = str(job.get("if", ""))
        # These decide whether to run and what to record, not what the check reports.
        if name in ("changes", "remember", "scan-logs") or dispatch_or_full_only(condition):
            continue
        if not gate and condition == "github.workflow == 'Gate'":
            continue
        directory = job.get("defaults", {}).get("run", {}).get(
            "working-directory", workflow.get("defaults", {}).get("run", {}).get("working-directory", ""))
        steps = job.get("steps", [])
        found |= step_inputs(steps, directory, seen)
        runs += [step.get("run", "") for step in steps]
        spock_bins |= any(step.get("uses") == SPOCK_BINS for step in steps)
    if spock_bins:
        runs += [(ROOT / script).read_text() for script in found if script.endswith(".sh")]
        found |= spock_bins_inputs("\n".join(runs))
    return found


def decides(suite: str, path: str) -> bool:
    return not any(path.startswith(prefix) for key in ("*", suite) for prefix in NOT_INPUTS.get(key, {}))


def gate_suite_inputs(suite: str) -> set[str]:
    jobs = workflows()[GATE]["jobs"]
    names = [suite] + (["spock-rust-tests"] if suite == "spock" else [])
    found = {GATE}
    for name in names:
        found |= job_inputs(jobs[name]["uses"].removeprefix("./"))
    return {path for path in found if decides(suite, path)}


def pathspecs(path: str, step: str, env: dict[str, str]) -> list[list[str]]:
    """The pathspecs each `git diff` of a workflow's filter step is given."""
    script = next(s["run"] for s in workflows()[path]["jobs"]["changes"]["steps"] if s.get("id") == step)
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "specs"
        fake = 'git() { while [[ $1 != -- ]]; do shift; done; shift; printf "%s\\t%s\\n" "${name:-}" "$*" >> "$LOG"; }\n'
        subprocess.run(["bash", "-euo", "pipefail", "-c", fake + script], check=True, capture_output=True,
                       cwd=ROOT, env={**os.environ, **env, "LOG": str(log), "GITHUB_OUTPUT": f"{tmp}/out"})
        calls = {}
        for line in log.read_text().splitlines():
            name, specs = line.split("\t")
            calls.setdefault(name, []).extend(specs.split(" "))
        return calls


def listed(specs: list[str]) -> set[str]:
    out = subprocess.check_output(["git", "ls-files", "-z", "--", *specs], cwd=ROOT)
    return set(out.decode().split("\0"))


class Records(unittest.TestCase):
    def assert_covered(self, inputs: set[str], keyed) -> None:
        missing = sorted(path for path in inputs if not keyed(path))
        self.assertEqual(missing, [], f"{len(missing)} inputs outside the key")

    def test_the_derivation_reaches_actions_scripts_recipes_and_crates(self):
        """Without these, the tests below would pass by deriving nothing."""
        for suite, paths in {
            "verdicts": ["ci/elabdiff.py", "ci/refusals.py", "ci/verdicts_quick.txt", "spock/Cargo.toml",
                         "tools/spock/ir_dump.rs", ".github/actions/forge/action.yml"],
            "surface": ["spock/crates/spock_ir/src/lib.rs", "tools/surface/d0_mutants.sh"],
            "spock": ["ci/props_expected.txt"],
            "spock-perf": ["spock/bench/perf/justfile"],
        }.items():
            with self.subTest(suite=suite):
                self.assertEqual(sorted(set(paths) - gate_suite_inputs(suite)), [])

    def test_a_build_reads_more_than_the_crate_sources_of_the_workspace(self):
        """A small workspace, since no file in the repository uses these yet."""
        files = {
            "spock/Cargo.toml": '[workspace]\n[workspace.dependencies]\nshared = { path = "../libs/shared" }\n',
            "spock/crates/a/Cargo.toml": '[package]\nname = "a"\n[dependencies]\n'
                                         'ext = { path = "../../../tools/ext" }\nshared.workspace = true\n',
            "spock/crates/a/src/lib.rs": 'const X: &str = include_str!(\n    "../../b/table.txt"\n);\n'
                                         'const Y: &[u8] = include_bytes!("blob.bin");\n',
            "spock/crates/a/src/blob.bin": "",
            "spock/crates/a/build.rs": 'fn main() { std::fs::read("schema.txt"); std::fs::read("../../../docs/x.txt"); }\n',
            "spock/crates/a/schema.txt": "",
            "spock/crates/b/table.txt": "",
            "docs/x.txt": "",
            "tools/ext/Cargo.toml": '[package]\nname = "ext"\n[dependencies]\ninner = { path = "../inner" }\n',
            "tools/ext/src/lib.rs": "",
            "tools/inner/Cargo.toml": '[package]\nname = "inner"\n',
            "tools/inner/src/lib.rs": "",
            "libs/shared/Cargo.toml": '[package]\nname = "shared"\n',
            "libs/shared/src/lib.rs": "",
        }
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in files.items():
                path = Path(tmp, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            caches = (manifests, rust_reads)
            for cache in caches:
                cache.cache_clear()
            try:
                with patch(f"{__name__}.ROOT", Path(tmp)), patch(f"{__name__}.tracked", lambda: frozenset(files)):
                    found = cargo_inputs("cargo build -p a")
            finally:
                for cache in caches:
                    cache.cache_clear()
        self.assertEqual(sorted(set(files) - found), [])

    def test_a_cargo_config_that_does_not_exist_yet_is_already_keyed(self):
        """Cargo reads it as soon as someone adds it, so the key has to name it before then."""
        filters = parse_filters((ROOT / GATE).read_text())
        lookup = next(s["run"] for s in workflows()[GATE]["jobs"]["changes"]["steps"] if s.get("id") == "memo")
        builders = [suite for suite in re.findall(r"--suite (\S+)", lookup)
                    if "spock/Cargo.lock" in gate_suite_inputs(suite)]
        self.assertIn("discipline", builders)
        for suite in builders:
            for path in (".cargo/config.toml", ".cargo/config"):
                with self.subTest(suite=suite, path=path):
                    self.assertTrue(memo.matches(path, filters[suite]))

    def test_every_keyed_suite_covers_what_its_jobs_read(self):
        filters = parse_filters((ROOT / GATE).read_text())
        lookup = next(s["run"] for s in workflows()[GATE]["jobs"]["changes"]["steps"] if s.get("id") == "memo")
        for suite in re.findall(r"--suite (\S+)", lookup):
            with self.subTest(suite=suite):
                self.assert_covered(gate_suite_inputs(suite),
                                    lambda path: memo.matches(path, filters[suite]))

    def test_every_recorded_commit_suite_covers_what_its_jobs_read(self):
        sha = "a" * 40
        env = {"BASE": sha, "SOURCE": sha, "GITHUB_EVENT_NAME": "push",
               "PASSED_invocation_cover": sha, "PASSED_spock_perf": sha}
        gate = pathspecs(GATE, "pathspecs", env)
        for suite in ("invocation-cover", "spock-perf"):
            with self.subTest(suite=suite):
                self.assert_covered(gate_suite_inputs(suite), listed(gate[suite]).__contains__)
        with self.subTest(suite="spec-freeze"):
            keyed = listed(["formal", ".github/workflows/spec-freeze.yml"])
            self.assert_covered(gate_suite_inputs("spec-freeze"), keyed.__contains__)
        with self.subTest(suite="strict-acceptance"):
            specs = [s for call in pathspecs(STRICT, "filter", env).values() for s in call]
            inputs = job_inputs(STRICT, gate=False) | {"ci/scan_cache_logs.py", ".github/workflows/cache-log-scan.yml"}
            inputs = {path for path in inputs if decides("strict-acceptance", path)}
            self.assert_covered(inputs, listed(specs).__contains__)

    def test_the_coverage_guard_starts_on_what_its_job_reads(self):
        """It has no record, but a path that is missing here could change the automatic route unseen."""
        sha = "a" * 40
        env = {"BASE": sha, "SOURCE": sha, "GITHUB_EVENT_NAME": "merge_group"}
        started = listed(pathspecs(GATE, "pathspecs", env)["coverage-guard"])
        # check.py computes the paths of its library, so the guard asks it. The build enables the feature that
        # compiles source_certificate.rs, so the exceptions of the other suites do not hold here.
        library = guard.library()
        inputs = job_inputs(COVERAGE) | {GATE} | guard.READS | library | set(guard.specs())
        self.assertGreater(len(library), 100)
        for path in (guard.REQUESTS, "spock/crates/spock_engine/src/search.rs", "spock/Cargo.lock",
                     "ci/coverage_guard/observe.py", ".github/actions/lean/action.yml"):
            self.assertIn(path, inputs)
        self.assert_covered(inputs, started.__contains__)

    def test_full_verdicts_starts_on_what_it_reads_and_its_paths_are_keyed(self):
        workflow = workflows()[VERDICTS]
        paths = workflow.get("on", workflow.get("true"))["push"]["paths"]
        keyed = parse_filters((ROOT / GATE).read_text())["verdicts"]
        inputs = {path for path in job_inputs(VERDICTS, gate=False) if decides("verdicts", path)}
        with self.subTest("push paths cover the job"):
            self.assert_covered(inputs, lambda path: memo.matches(path, paths))
        with self.subTest("the key covers the push paths"):
            started = {path for path in tracked() if memo.matches(path, paths)}
            self.assert_covered(started, lambda path: memo.matches(path, keyed))


if __name__ == "__main__":
    unittest.main()
