"""Automatic coverage may not depend on which model it is.

    python3 -B guard.py BINARY [finite] [symbolic]

Each fixture is checked by the installed route in a home of its own that starts empty, then once more after it was moved,
after everything in it was renamed, and after it was laid out anew. Nothing but those three things differs, so the
strategy, the obligations, the budgets and the verdict have to be the same. For the first fixture a budget that is keyed
by the name, the path or the text of the model is then planted, and the same comparison has to find each.

On Linux no process may read a file of the checkout besides the checker and the Lean library that it compiles (strace), and
a run that is made to read the tables of the lane tests has to be found. The code of the route may not name a file of
models in this repository or its digest, and no part of it may quote the names of two models, which is how a table inside
the code would know them.
"""
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

import observe

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FRONTEND = "formal/experimental/f0/frontend"
CHECKER = f"{FRONTEND}/cli/check.py"
# What the checker may read of this checkout, besides its library. A table, a hint or a saved proof is none of it.
READS = {CHECKER, *(f"{FRONTEND}/cli/{name}.lean" for name in (
             "Propose", "Audit", "FairReachReview", "FairReachConfirm", "ExcludedPropose", "ExcludedReview",
             "ExcludedConfirm", "Subject", "AssumeSubject", "SymSubject")),
         f"{FRONTEND}/v11_sym/native.py", "formal/Surface/lean-toolchain",
         # Exact CLI inputs, scanned and traced like the checker. Language has no standalone receipt.
         *(f"{FRONTEND}/statement_v11/{name}" for name in (
             "p1.json", "p1_assume.json", "p1_behavior.json", "p1_branch.json", "p1_compose.json",
             "p1_confined.json", "p1_fair_refine.json", "p1_fair_reach.json", "p1_excluded_successor.json", "p1_omission.json",
             "p1_orbit.json", "p1_past.json",
             "p1_placed_behavior.json", "p1_prob.json", "p1_ranking.json", "p1_recurrence.json", "p1_spec_rank.json",
             "p1_refine.json", "p1_step.json",
             "p1_temporal.json", "p1_inductive.json", "p1_hidden.json", "p1_progress.json", "p1_continuation.json")),
         *(f"{FRONTEND}/v11_ranked_map/{name}.py" for name in ("spec_run", "ranked", "declared")),
         f"{FRONTEND}/v11_recurrence/run.py",
         "ci/coverage_guard/observe.py",
         # The automatic proposer, and the parts of the proof engine's lanes that it runs. No table is among them.
         *(f"{FRONTEND}/v11_sym/auto/{name}.py" for name in ("propose", "policy", "syntax", "laws", "pairs", "guards",
                                                             "bounds", "repeats", "clausal")),
         *(f"{FRONTEND}/v11_sym/synthesis/{name}.py" for name in ("synth", "language", "limits")),
         *(f"{FRONTEND}/v11_sym/{name}.py" for name in ("prove", "receipts", "slots")),
         # The proposer's digest of what decides a proposal opens these. It runs none of them.
         f"{FRONTEND}/v11_sym/auto/native.py", f"{FRONTEND}/v11_sym/synthesis/native.py", f"{FRONTEND}/v11_rank/native.py",
         f"{FRONTEND}/cli/induction.py", f"{FRONTEND}/v11/prove.py", f"{FRONTEND}/v11_rank/rank.py",
         f"{FRONTEND}/canonical/claim_scope.py",
         f"{FRONTEND}/worker_limit.py",
         "formal/experimental/f0/cache_build.py"}
# Where the binary chooses what to ask for. Its tests are at the end.
REQUESTS = "spock/crates/spock/src/source_certificate.rs"
SELECTORS = (REQUESTS, "spock/crates/spock/src/source_certificate/spec_rank.rs",
             "spock/crates/spock/src/source_certificate/fair_reach.rs",
             "spock/crates/spock/src/source_certificate/excluded.rs")
# Tables with a row for each model, for the tests of single lanes. No answer of the CLI may come from one.
LANE_TABLES = [f"{FRONTEND}/{name}" for name in ("v11_cert/models.tsv", "v11_progress/targets.tsv", "v11_sym/targets.tsv")]
# Where the models are that coverage is counted over, and how each is declared.
CORPUS = ("spock/specs/", "spock/examples/")
MODEL = re.compile(rb"^\s*(?:pub\s+)?model\s+(\w+)", re.M)
# Names of models there that the route quotes for a reason of its own. A new one needs a reason too.
WORDS = dict(
    failure="a field of a certificate and of an answer: what goes wrong at the end of a trace",
    fair="a field of an answer, and the standing of a request whose spec states a fairness",
    inductive="a setting of the language",
    json="an argument in a comment of SemQuote.lean, and a part of a function's path in source_certificate.rs",
    live="a word for a kind of property in V11TemporalSearch.lean",
    m="the tag of a map in a certificate, and a name in a term of V11RefineFast.lean",
    refinement="a field of a certificate and of an answer",
    tail="a field of a block in the syntax tree, and a function of the language",
    trace="a field of a certificate and of the engine's answer")
# What stands between two cells of a table in code: quotes, tabs, ends of lines and the `::` of file::model.
CELLS = re.compile(r"""["'\t\n]|::""")
# The path that a process asked for, and the one that the system opened. Only the second is whole if the first is relative.
ASKED = re.compile(r'\bopen(?:at2?)?\((?:(?:AT_FDCWD|\d+)(?:<[^>]*>)?, )?"((?:[^"\\]|\\.)*)"')
GIVEN = re.compile(r"= \d+<([^>]*)>")
SECONDS = 1200


class Failure(Exception):
    pass


class Extra(Failure):
    """The automatic route read files that it has no use for."""

    def __init__(self, label: str, files: list[str]) -> None:
        super().__init__(f"{label}: the automatic route read {files}")
        self.files = files


@dataclass(frozen=True)
class Fixture:
    file: str
    model: str
    engine: str
    route: str | None
    renames: dict[str, str]


FIXTURES = {
    "finite": Fixture("finite.spock", "shared_lock", "finite", None, dict(
        Dial="Wheel", notch="cog", init="wheel_opening", turn="wheel_advance", never_eight="skips_one",
        shared_lock="z9_unseen")),
    "symbolic": Fixture("symbolic.spock", "busy_gate", "induction", "symbolic", dict(
        VISITORS="TALLY_MAX", State="TallyPair", entered="ups_seen", gone="downs_seen", init="tally_opening",
        next="tally_advance", enter="count_up", leave="count_down", ordered="tally_in_order", bounded="tally_in_range",
        busy_gate="z9_unseen")),
}
# The keys of a model that are its own. The left side of these settings is the language.
SETTINGS = re.compile(r"^(\s*)(init|next)( = )", re.M)


@dataclass(frozen=True)
class Variant:
    name: str
    path: str
    text: str
    model: str
    renames: dict[str, str] = field(default_factory=dict)


def renamed(text: str, names: dict[str, str]) -> str:
    """Every declared name replaced, in one pass. The settings `init` and `next` are words of the language."""
    kept = SETTINGS.sub(lambda m: f"{m[1]}@{m[2]}@{m[3]}", text)
    word = re.compile(r"(?<![\w@])(" + "|".join(sorted(map(re.escape, names), key=len, reverse=True)) + r")(?![\w@])")
    return re.sub(r"@(\w+)@", r"\1", word.sub(lambda m: names[m[1]], kept))


def reformatted(text: str) -> str:
    """The same tokens on other lines and columns, with other comments."""
    code = [line for line in text.splitlines() if not line.lstrip().startswith("//")]
    spread = "\n".join(line.replace("{ ", "{\n        ").replace(" }", "\n }") for line in code)
    return "// Laid out anew.\n\n\n" + re.sub(r"^ +", lambda m: "   " + m[0], spread, flags=re.M) + "\n\n// The end.\n"


def variants(fixture: Fixture) -> list[Variant]:
    text = (HERE / fixture.file).read_text()
    new = fixture.renames
    if len(set(new.values())) != len(new) or any(re.search(rf"\b{re.escape(x)}\b", text) for x in new.values()):
        raise Failure(f"{fixture.file}: the new names must be new and distinct")
    return [Variant("base", fixture.file, text, fixture.model),
            Variant("moved", "elsewhere/deeper/other.spock", text, fixture.model),
            Variant("renamed", fixture.file, renamed(text, new), new[fixture.model], new),
            Variant("reformatted", fixture.file, reformatted(text), fixture.model)]


def restored(value: object, names: dict[str, str]) -> object:
    """An observation in the names of the base."""
    if isinstance(value, str):
        return renamed(value, {new: old for old, new in names.items()}) if names else value
    if isinstance(value, list):
        return [restored(x, names) for x in value]
    if isinstance(value, dict):
        return {restored(k, names): restored(v, names) for k, v in value.items()}
    return value


def differences(a: object, b: object, at: str = "") -> Iterator[str]:
    if isinstance(a, dict) and isinstance(b, dict):
        for key in sorted(a.keys() | b.keys(), key=str):
            if key not in a or key not in b:
                yield f"{at}.{key}: only in one"
            else:
                yield from differences(a[key], b[key], f"{at}.{key}")
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            yield f"{at}: {len(a)} and {len(b)} entries"
        for i, (x, y) in enumerate(zip(a, b)):
            yield from differences(x, y, f"{at}[{i}]")
    elif type(a) is not type(b) or a != b:
        yield f"{at}: {str(a)[:200]!r} and {str(b)[:200]!r}"


def shape(seen: dict, exit_code: int, result: dict, names: dict[str, str]) -> dict:
    """What must not depend on the model's identity. Only the digest of the request does, by design."""
    result = json.loads(json.dumps(result))
    result.get("receipt", {}).pop("request", None)
    jobs = seen["jobs"]
    return restored(dict(
        strategy=dict(settings=seen["settings"], engine=seen["engine"], routes=[j["route"] for j in jobs],
                      commands=[p["command"] for p in seen["processes"]],
                      certificates=[j["certificates"] for j in jobs]),
        obligations=[j["obligations"] for j in jobs],
        budgets=[dict(process=p["command"][0], **p["limits"]) for p in seen["processes"]],
        attempt=seen["attempt"],
        verdict=dict(exit=exit_code, result=result)), names)


def library(root: Path = ROOT) -> set[str]:
    """The Lean sources that the checker compiles for every model. Any other Lean file may be about one of them."""
    return {str(path.resolve().relative_to(root)) for path in observe.load(root / CHECKER).SOURCES.values()}


def known(code: dict[str, str], specs: dict[str, bytes]) -> list[str]:
    """Where the code of the route names models of this repository: their file, its digest, or two of them together."""
    if not specs:
        raise Failure("there is no .spock file whose name the code could have")
    names = {Path(path).name for path in specs}
    models = {name.decode() for path, text in specs.items() if path.startswith(CORPUS) for name in MODEL.findall(text)}
    digests = {sha256(text).hexdigest(): path for path, text in specs.items()}
    found = []
    for path, text in sorted(code.items()):
        found += [f"{path}: {name}" for name in sorted(names & set(re.findall(r"[\w.-]+\.spock\b", text)))]
        written = {x.lower() for x in re.findall(r"[0-9a-fA-F]{64}", text)}
        found += [f"{path}: the digest of {digests[x]}" for x in sorted(digests.keys() & written)]
        if len(quoted := sorted((models - WORDS.keys()) & set(CELLS.split(text)))) > 1:
            found.append(f"{path}: the models {', '.join(quoted)} (a word that is no model here needs a reason in WORDS)")
        if path in SELECTORS and (more := re.findall(r"include(?:_str|_bytes)?!", text)):
            found.append(f"{path}: {more[0]} brings in a file that is not looked at")
    return found


def route(allowed: set[str]) -> dict[str, str]:
    """The code that every request passes through."""
    code = {path: (ROOT / path).read_text() for path in allowed}
    return code | {path: (ROOT / path).read_text().split("#[cfg(test)]\nmod ")[0] for path in SELECTORS}


def specs() -> dict[str, bytes]:
    listed = subprocess.run(["git", "ls-files", "-z", "*.spock"], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    return {path: (ROOT / path).read_bytes() for path in listed.stdout.split("\0") if path and (ROOT / path).is_file()}


def opened(trace: Iterable[str], root: Path = ROOT) -> set[str]:
    """The files of the checkout that a process opened."""
    found = set()
    # Most lines are about the toolchain. One about the checkout has its root in it: strace writes whole paths (`-y`).
    paths = {path for line in trace if str(root) in line for path in ASKED.findall(line) + GIVEN.findall(line)}
    for path in paths:
        full = Path(os.path.normpath(path))
        if full.is_absolute() and full.is_relative_to(root) and full.is_file():
            found.add(str(full.relative_to(root)))
    return found


def forbidden(trace: Iterable[str], allowed: set[str], root: Path = ROOT) -> list[str]:
    """Those of them that the automatic route has no use for."""
    return sorted(opened(trace, root) - allowed)


def inspect(label: str, trace: Path, allowed: set[str]) -> None:
    """Every run reads the checker, so a trace without it shows nothing about the other files."""
    if not trace.is_file():
        raise Failure(f"{label}: strace left no trace")
    with trace.open(errors="replace") as lines:
        found = opened(lines)
    if CHECKER not in found:
        raise Failure(f"{label}: strace did not see the checker, only {len(found)} other files of the checkout")
    if extra := sorted(found - allowed):
        raise Extra(label, extra)


@dataclass(frozen=True)
class Bench:
    """A place outside the checkout with an empty home. Only the toolchains come from outside."""
    binary: Path
    place: Path
    # The files of the checkout that the route may read.
    allowed: set[str]

    def prepare(self) -> None:
        for name in ("home", "tmp", "bin", "specs"):
            (self.place / name).mkdir()
        shim = self.place / "bin/python3"
        shim.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I -B "{HERE / "observe.py"}" "$@"\n')
        shim.chmod(0o755)

    def source(self, variant: Variant) -> Path:
        """Only a variant that says so is anywhere else than the base, and a planted path has to be the same one."""
        source = self.place / "specs" / variant.path
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(variant.text)
        return source

    def observe(self, label: str, variant: Variant, seed: dict[str, str] | None = None,
                tables: list[str] | None = None) -> tuple[dict, dict[str, str]]:
        """The shape of one check, and what the model was known by. `tables` are read as a lookup would."""
        source = self.source(variant)
        record, trace = self.place / f"{label}.json", self.place / f"{label}.trace"
        env = {k: os.environ[k] for k in ("LANG", "LC_ALL", "USER") if k in os.environ}
        env |= dict(HOME=str(self.place / "home"), TMPDIR=str(self.place / "tmp"),
                    PATH=f"{self.place / 'bin'}{os.pathsep}{os.environ['PATH']}",
                    ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
                    COVERAGE_GUARD_RECORD=str(record))
        if seed is not None:
            env["COVERAGE_GUARD_SEED"] = json.dumps(seed)
        if tables is not None:
            env["COVERAGE_GUARD_TABLES"] = json.dumps([str(ROOT / path) for path in tables])
        command = [str(self.binary), "check", str(source), "--model", variant.model, "--experimental-source-certificate"]
        if sys.platform == "linux":
            command = ["strace", "-f", "-y", "--seccomp-bpf", "-qq", "-s", "4096", "-e", "trace=open,openat,openat2",
                       "-o", str(trace), *command]
        start = perf_counter()
        done = subprocess.run(command, cwd=self.place, env=env, stdout=subprocess.PIPE, timeout=SECONDS)
        if not record.exists():
            raise Failure(f"{label}: the checker was not observed, exit {done.returncode}: {done.stdout[:2000]!r}")
        seen, result = json.loads(record.read_text()), json.loads(done.stdout)["result"]
        print(f"{label}: {perf_counter() - start:.1f}s, exit {done.returncode}, {result['status']}, "
              f"{result.get('engine') or result.get('reason')}", flush=True)
        if sys.platform == "linux":
            inspect(label, trace, self.allowed)
        return shape(seen, done.returncode, result, variant.renames), seen["identity"]


def sound(label: str, fixture: Fixture, seen: dict) -> None:
    """The base is settled by the route that it is here for, and nobody helped."""
    result, strategy = seen["verdict"]["result"], seen["strategy"]
    if (seen["verdict"]["exit"], result["status"], result.get("engine")) != (0, "verified-full", fixture.engine):
        raise Failure(f"{label}: expected a full proof by {fixture.engine}: {json.dumps(seen['verdict'])}")
    if fixture.route is not None and strategy["routes"] != [fixture.route]:
        raise Failure(f"{label}: expected the route {fixture.route}: {strategy['routes']}")
    if not seen["budgets"] or not seen["obligations"] or not all(seen["obligations"]):
        raise Failure(f"{label}: nothing to compare")
    # A hint or a row of a table that comes with the request. It is null or not there without one.
    helped = {k: v for k, v in strategy["settings"].items() if k not in ("consent", "limit") and v is not None}
    if helped or strategy["settings"].get("consent") is not False:
        raise Failure(f"{label}: the request has more than the source: {helped or strategy['settings']}")


# What each variant changes, and must be seen to change. Otherwise its comparison says nothing.
CHANGES = dict(moved="path", renamed="name", reformatted="text")


def same(label: str, base: dict, other: dict) -> None:
    if found := list(differences(base, other)):
        raise Failure(f"{label}: automatic coverage depends on which model it is:\n  " + "\n  ".join(found[:20]))


Observer = Callable[..., tuple[dict, dict[str, str]]]


def compare(name: str, fixture: Fixture, observe: Observer) -> dict[str, tuple[dict, dict[str, str]]]:
    seen = {}
    for variant in variants(fixture):
        label = f"{name}-{variant.name}"
        seen[variant.name] = observe(label, variant)
        if variant.name == "base":
            sound(label, fixture, seen["base"][0])
            continue
        key = CHANGES[variant.name]
        if seen[variant.name][1][key] == seen["base"][1][key]:
            raise Failure(f"{label}: the {key} is still the same")
        if key != "path" and seen[variant.name][1]["path"] != seen["base"][1]["path"]:
            raise Failure(f"{label}: this one was moved as well")
        same(label, seen["base"][0], seen[variant.name][0])
    return seen


def planted(name: str, fixture: Fixture, observe: Observer, seen: dict[str, tuple[dict, dict[str, str]]]) -> None:
    """A budget keyed by one part of the base's identity leaves the verdict as it is, and must still be found."""
    base = variants(fixture)[0]
    for variant, key in CHANGES.items():
        faulty, _ = observe(f"{name}-seeded-{key}", base, {key: seen["base"][1][key]})
        if faulty["verdict"] != seen["base"][0]["verdict"]:
            raise Failure(f"the planted {key} override changed the verdict, so it shows nothing about the comparison")
        try:
            same(f"{name}-seeded-{key}", faulty, seen[variant][0])
        except Failure as error:
            if ".budgets" not in str(error):
                raise
            print(f"found the planted override by {key}", flush=True)
        else:
            raise Failure(f"the guard missed a budget that is keyed by the {key} of the model")


def consulted(name: str, fixture: Fixture, bench: Bench) -> None:
    """A lookup in a table must be found whatever the table is called, and if it changes nothing."""
    try:
        bench.observe(f"{name}-tables", variants(fixture)[0], tables=LANE_TABLES)
    except Extra as error:
        if error.files != LANE_TABLES:
            raise
        print(f"found the planted lookups in {', '.join(LANE_TABLES)}", flush=True)
    else:
        raise Failure("the guard missed a lookup in a table of models")


def main() -> None:
    binary = Path(sys.argv[1]).resolve(strict=True)
    names = sys.argv[2:] or list(FIXTURES)
    if unknown := set(names) - FIXTURES.keys():
        raise SystemExit(f"coverage guard: no fixture {sorted(unknown)}")
    if sys.platform != "linux":
        print("not Linux: which files the checker reads is not looked at", flush=True)
    elif shutil.which("strace") is None:
        raise SystemExit("coverage guard: strace is not installed")
    allowed = READS | library()
    # Only the binary itself, and nothing that a build could leave beside it.
    itself = {str(binary.relative_to(ROOT))} if binary.is_relative_to(ROOT) else set()
    with tempfile.TemporaryDirectory() as place:
        bench = Bench(binary, Path(place).resolve(), allowed | itself)
        bench.prepare()
        try:
            if named := known(route(allowed), specs()):
                raise Failure("the automatic route knows models by name:\n  " + "\n  ".join(named))
            for i, name in enumerate(names):
                seen = compare(name, FIXTURES[name], bench.observe)
                if i == 0 and sys.platform == "linux":
                    consulted(name, FIXTURES[name], bench)
                if i == 0:
                    planted(name, FIXTURES[name], bench.observe, seen)
        except Failure as error:
            raise SystemExit(f"coverage guard failed: {error}") from None
    print(f"passed: {', '.join(names)}", flush=True)


if __name__ == "__main__":
    main()
