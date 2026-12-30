"""Experimental supplemental registrations. No raw coverage credit.

The matrix selects paired producers before reading any results. For a complete report,
rebuild the milestone from the hosted artifact and six independently pinned
exports. A saved milestone alone cannot establish any registration.
"""
import argparse
from collections import Counter
from collections.abc import Iterable, KeysView
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Literal

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from supplemental import milestone
from supplemental.flag_adapter import profiles as flags
from cases import CLI, FLAGS, HERE
from decl_evidence import PROFILE
from expansion import PAIRS, files, fixture
import grade_evidence
from grades import GRADE
from inventory import require
import profile_evidence
from validate import ALL, CORPUS, same_json, unique


Kind = Literal["trace", "rank", "grade", "profile", "guard", "pattern"]
Scope = Literal["declaration only", "projected ranking only", "grade only", "opt-in only"]
COUNTS: dict[Scope, int] = {
    "declaration only": 3, "projected ranking only": 1, "grade only": 5, "opt-in only": 5,
}
HIDDEN = "setting.hidden"
RETRY = "chance.retry"
RANK_CONTROL = CLI.parent / "v11/controls/ranking_eventually.spock"
PacketPaths = dict[str, tuple[Path, Path]]


@dataclass(frozen=True)
class Registration:
    key: str
    producer: Kind
    evidence: Scope
    entry: str
    pairs: tuple[tuple[str, str], ...]
    profile: tuple[str, ...] = tuple(PROFILE)

    @property
    def collector(self) -> Path:
        return PAIRS / COLLECTORS[self.producer]

    def inputs(self) -> set[str]:
        paths = set(files(self.entry))
        if self.producer == "rank":
            paths.add(str(RANK_CONTROL))
        if self.producer in ("profile", "guard", "pattern"):
            # The gate collection checks both refusals. Each extension also
            # checks that its own build still refuses the other extension.
            for stem in profile_evidence.profile_controls.REFUSALS:
                paths.update(files(flags.entry(stem)))
        return paths

    def describe(self) -> dict:
        validator = milestone.producer_for(self.producer).validate
        result = dict(producer=self.producer, evidence=self.evidence, entry=self.entry, pairs=self.pairs,
                      profile=self.profile, inputs=sorted(self.inputs()), collector=str(self.collector),
                      validator=f"{validator.__module__}.{validator.__name__}")
        if self.producer in ("guard", "pattern"):
            stem = flags.GUARD if self.producer == "guard" else flags.PATTERN
            result.update(flags=flags.FLAGS, features=flags.profiles(stem))
        else:
            result["flags"] = FLAGS
            if self.producer == "grade":
                result["grade_flag"] = GRADE
        return result


COLLECTORS: dict[Kind, str] = {
    "trace": "last/trace_controls.py", "rank": "last/rank_controls.py",
    "grade": "last/grade_controls.py", "profile": "first/profile_controls.py",
    "guard": "flag_profiles/check.py", "pattern": "flag_profiles/check.py",
}


def registrations() -> Iterable[Registration]:
    trace = milestone.check.trace_controls
    for name in ("inputs", "environment", "log"):
        pairs = tuple((good, bad) for setting, good, bad in trace.PAIRS if setting == name)
        yield Registration("setting." + name, "trace", "declaration only", trace.ENTRY, pairs)
    yield Registration("setting.rankings", "rank", "projected ranking only", milestone.check.rank_controls.ENTRY,
                       (("decreasing", "constant_rank"),))
    for stem, key in milestone.GRADE_LABELS.items():
        entry = str(grade_evidence.PAIRS[stem][0])
        yield Registration(key, "grade", "grade only", entry, ((stem + "_ok", stem + "_bad"),))
    for stem, key in profile_evidence.LABELS.items():
        yield Registration(key, "profile", "opt-in only", fixture("first/" + stem),
                           (profile_evidence.profile_controls.models(stem),))
    # The action guard feature belongs to spock_types, outside the CLI's profile.
    yield Registration(flags.IDS[flags.GUARD], "guard", "opt-in only", flags.entry(flags.GUARD),
                       (flags.models(flags.GUARD),), ("experimental-ghost-carriers",))
    yield Registration(flags.IDS[flags.PATTERN], "pattern", "opt-in only", flags.entry(flags.PATTERN),
                       (flags.models(flags.PATTERN),), (*flags.GATE, "experimental-predicate-patterns"))


def changed_path(name: str) -> Path:
    # Validate before Path normalizes the spelling. A deletion is still an input.
    require(isinstance(name, str) and name.isprintable() and name.strip() == name
            and not re.match("[A-Za-z]:", name) and "\\" not in name
            and not {"", ".", "..", ".git"}.intersection(name.split("/")),
            f"expected a repository-relative path, got {name!r}")
    return Path(name)


def select(changed: Iterable[str] | None = None) -> dict[str, Registration]:
    """Select by source closure, including isolation fixtures, before packet validation."""
    registry = {}
    for item in registrations():
        require(item.key not in registry, f"duplicate registration {item.key}")
        require(item.key not in ALL, f"raw registration overlap {item.key}")
        producer = milestone.producer_for(item.producer)
        require(item.pairs and producer.evidence == item.evidence and producer.duty == milestone.compare.duty(item.key),
                f"wrong producer scope for {item.key}")
        registry[item.key] = item
    require(Counter(item.evidence for item in registry.values()) == COUNTS, "wrong supplemental counts")
    if changed is None:
        return registry
    require(not isinstance(changed, (str, bytes)), "expected a list of repository-relative paths")
    paths = {changed_path(path) for path in changed}
    for path in paths - {item.collector for item in registry.values()}:
        # The CLI, engine, dumpers and Lean controls have transitive runtime
        # dependencies across both trees. The known rank fixture is local.
        if path != RANK_CONTROL and path.parts[0] in ("formal", "spock"):
            return registry
        if (HERE in path.parents or PAIRS in path.parents) and (
                path.suffix in (".py", ".justfile", ".tsv")
                or path.name in ("justfile", "sources.sha256", "version.txt")):
            return registry
    return {key: item for key, item in registry.items()
            if item.collector in paths or paths.intersection(map(Path, item.inputs()))}


def checkout(revision: str) -> None:
    require(re.fullmatch("[0-9a-f]{40}", revision) and revision != "0" * 40, "expected a full revision")
    if Path(".git").exists():
        head = subprocess.check_output(["git", "--no-replace-objects", "rev-parse", "HEAD"], text=True).strip()
        require(head == revision, "stale checkout revision")
        require(not subprocess.check_output(["git", "--no-replace-objects", "status", "--porcelain"]),
                "dirty checkout")
    else:
        require(os.environ.get("GITHUB_SHA") == revision, "missing or stale checkout revision")


def export(output: Path, kind: Kind, raw: bytes, pins: dict) -> tuple[Path, Path]:
    require(raw.endswith(b"\n") and raw.count(b"\n") == 1, f"expected one {kind} export")
    paths = output / (kind + ".json"), output / (kind + ".pins.json")
    with paths[0].open("xb") as packet:
        packet.write(raw)
    with paths[1].open("x") as record:
        print(json.dumps(pins, allow_nan=False), file=record)
    return paths


def standard_tools() -> dict[str, str]:
    return milestone.check.rank_controls.tool_digests(CORPUS["check"].compiler())


def invocation(kind: Kind, revision: str) -> tuple[list[str], dict[str, str]]:
    command = [sys.executable, "-B", str(PAIRS / COLLECTORS[kind])]
    imports = [HERE]
    if kind == "trace":
        imports.append(CLI)
    if kind == "profile":
        imports.append(PAIRS / "middle")
    env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, imports)))
    if kind in ("trace", "rank", "profile"):
        env[kind.upper() + "_CONTROLS_JSON"] = revision
    else:
        command.append(revision)
    return command, env


def producer_kinds(selected: dict[str, Registration]) -> KeysView[Kind]:
    kinds = dict.fromkeys(item.producer for item in selected.values()).keys()
    isolation = milestone.FLAG_IDS.keys()
    require(kinds.isdisjoint(isolation) or isolation <= kinds, "missing isolation profile")
    return kinds


def collect(selected: dict[str, Registration], revision: str, output: Path) -> PacketPaths:
    """Execute fixed producer entry points. No observations or expected answers enter their commands."""
    checkout(revision)
    kinds = producer_kinds(selected)
    require(not output.resolve().is_relative_to(Path.cwd().resolve()), "keep exports outside the checkout")
    output.mkdir(mode=0o700)
    standard = [kind for kind in kinds if kind not in milestone.FLAG_IDS]
    packets = {}
    if standard:
        subprocess.run(["just", "-f", PAIRS / "last/justfile", "build"], check=True, stdout=sys.stderr)
        tools = standard_tools()
        for kind in standard:
            command, env = invocation(kind, revision)
            raw = subprocess.run(command, env=env, check=True, stdout=subprocess.PIPE).stdout
            require(standard_tools() == tools, "changed collection tools")
            run = json.loads(raw, object_pairs_hook=unique)["run"]
            pins = dict(revision=revision, run=run, tools=tools, sha256=sha256(raw).hexdigest())
            packets[kind] = export(output, kind, raw, pins)

    if kinds & milestone.FLAG_IDS.keys():
        # One invocation builds the two isolated profiles. Each prints its
        # own independent tool and packet hashes before its build tree exits.
        command, env = invocation("guard", revision)
        result = subprocess.run(command, env=env, capture_output=True)
        print(result.stderr.decode(errors="replace"), end="", file=sys.stderr)
        result.check_returncode()
        records = [line for line in result.stderr.splitlines() if line.startswith(b"PINS ")]
        profiles = (("guard", flags.GUARD), ("pattern", flags.PATTERN))
        for (kind, stem), line, raw in zip(profiles, records, result.stdout.splitlines(keepends=True), strict=True):
            _, name, data = line.split(b" ", 2)
            require(name.decode() == stem, "wrong isolation profile pins")
            packets[kind] = export(output, kind, raw, json.loads(data, object_pairs_hook=unique))
    checkout(revision)
    return packets


def bind(item: Registration, pairs: list[tuple[dict, dict]], controls: list[dict], seen: set[str]) -> dict:
    """Match both observed sides against the preselected inputs, across producer boundaries."""
    for models, pair in zip(item.pairs, pairs, strict=True):
        for model, side in zip(models, pair, strict=True):
            require((side["entry"], side["model"], tuple(side["profile"])) == (item.entry, model, item.profile),
                    f"wrong registration side for {item.key}")
    sides = [side for pair in pairs for side in pair]
    if item.producer == "trace":
        sides.extend(controls)  # Ordered declarations also have audited requests.
    for side in sides:
        request = side["request"]
        require(request != "0" * 64 and request not in seen, f"empty or reused request for {item.key}")
        seen.add(request)
    return dict(item.describe(), witnesses=pairs, controls=controls)


def record_hidden(pairs: Iterable[tuple[dict, dict]], seen: set[str]) -> None:
    for pair in pairs:
        for side in pair:
            request = side["request"]
            require(request not in seen, "reused hidden request")
            seen.add(request)


def validate_selected(selected: dict[str, Registration], revision: str, packets: PacketPaths) -> dict:
    """Check entire producer exports, yielding witnesses only for the selected IDs."""
    registry = select()
    require(selected and all(registry.get(key) == item for key, item in selected.items()), "stale selection")
    kinds = producer_kinds(selected)
    require(packets.keys() == kinds, "expected one packet and pins per selected producer")
    recorded, result = {}, {}
    runs, requests = set(), set()
    for kind in kinds:
        producer = milestone.producer_for(kind)
        packet, pins = milestone.check.read_packet(*packets[kind], producer.validate)
        require(pins["revision"] == revision, "stale collection revision")
        require(pins["run"] not in runs, "reused collection run")
        runs.add(pins["run"])
        recorded[kind] = pins
        expected = {key for key, item in registry.items() if item.producer == kind}
        if kind == "trace":
            expected.add(HIDDEN)  # A required producer control, already in the raw matrix.
        for obs in producer.observations(packet):
            require(obs.key in expected, f"unexpected or repeated {kind} ID {obs.key}")
            expected.remove(obs.key)
            if obs.key == HIDDEN:
                record_hidden(obs.pairs, requests)
                continue
            row = bind(registry[obs.key], obs.pairs, obs.controls, requests)
            if obs.key in selected:
                result[obs.key] = row
        require(not expected, f"missing {kind} observations")
    require(result.keys() == selected.keys(), "incomplete supplemental selection")
    return dict(diagnostic=True, revision=revision, full=result.keys() == registry.keys(),
                selected=list(selected), recorded=recorded, registrations=result)


def report(artifact: Path, revision: str, runner: str, saved: Path, packets: PacketPaths) -> dict:
    selected = select()
    kinds = producer_kinds(selected)
    require(packets.keys() == kinds, "expected one packet and pins per producer")
    checked = milestone.report(artifact, revision, runner, {k: packets[k] for k in kinds})
    require(not checked["historical"] and checked["current"].keys() == kinds,
            "all collections must match the requested revision")
    raw = saved.read_bytes()
    require(same_json(json.loads(raw, object_pairs_hook=unique), checked),
            "saved milestone differs from validated evidence")

    rows = checked["rows"]
    require(len(rows) == checked["raw_totals"]["catalogued"] == 455, "unexpected catalog size")
    require(rows[HIDDEN]["raw"] == "checked" and not rows[HIDDEN]["semantic_checked"]
            and rows[HIDDEN]["supplemental"]["evidence"] == "declaration only", "wrong hidden scope")
    require(rows[RETRY]["raw"] == "partial" and not rows[RETRY]["semantic_checked"], "wrong retry scope")
    expected = {key: item.evidence for key, item in selected.items()}
    require(checked["pending_registrations"]["candidates"] == expected, "wrong pending IDs or scope")
    for kind, record in checked["current"].items():
        ids = [key for key, item in selected.items() if item.producer == kind]
        if kind == "trace":
            ids.append(HIDDEN)
        require(record["ids"] == sorted(ids), f"unexpected IDs for {kind}")

    # Each producer checks its own audits. Bind the displayed sides to the
    # selected inputs and reject request reuse across collection boundaries.
    seen = {side["request"] for row in rows.values() for side in row["pair"] if side["request"] is not None}
    record_hidden(rows[HIDDEN]["supplemental"]["pairs"], seen)
    result = {}
    for key, item in selected.items():
        row = rows[key]
        obs = row["supplemental"]
        require(row["raw"] == "untested" and not row["pair"] and not row["semantic_checked"]
                and obs["producer"] == item.producer and obs["evidence"] == item.evidence,
                f"wrong registration scope for {key}")
        result[key] = bind(item, obs["pairs"], obs["controls"], seen) | dict(raw=row["raw"])
    return dict(diagnostic=True, revision=revision, runner=runner, run=checked["run"], sha256=checked["sha256"],
                milestone_sha256=sha256(raw).hexdigest(), tools=checked["tools"],
                recorded={kind: record["recorded"] for kind, record in checked["current"].items()},
                raw_selected=checked["raw_selected"], raw_totals=checked["raw_totals"],
                existing={key: {field: rows[key][field] for field in ("raw", "duty", "semantic_checked", "reason")}
                          for key in (HIDDEN, RETRY)},
                supplemental_counts=Counter(item.evidence for item in selected.values()), registrations=result)


def packet_arguments(parser: argparse.ArgumentParser, *, required: bool) -> None:
    for kind in COLLECTORS:
        parser.add_argument("--" + kind, type=Path, nargs=2, metavar=("PACKET", "PINS"),
                            action="append", required=required)


def packet_paths(args: argparse.Namespace) -> PacketPaths:
    packets = {}
    for kind in COLLECTORS:
        paths = getattr(args, kind)
        if paths:
            require(len(paths) == 1, f"duplicate --{kind}")
            packets[kind] = tuple(paths[0])
    return packets


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    choose = commands.add_parser("select", help="list paired inputs, collectors and validators")
    choose.add_argument("changed", type=str, nargs="*", help="changed repository-relative paths (default all)")
    verify = commands.add_parser("report", allow_abbrev=False, help="check all registrations against a milestone")
    verify.add_argument("artifact", type=Path)
    verify.add_argument("revision")
    verify.add_argument("runner")
    verify.add_argument("saved", type=Path)
    packet_arguments(verify, required=True)
    args = parser.parse_args()
    try:
        if args.command == "select":
            result = {key: item.describe() for key, item in select(args.changed or None).items()}
        else:
            result = report(args.artifact, args.revision, args.runner, args.saved, packet_paths(args))
        output = json.dumps(result, indent=2, allow_nan=False, ensure_ascii=False)
    except (OSError, ValueError) as error:
        parser.error(f"invalid registration evidence: {error}")
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError, RecursionError):
        parser.error("malformed registration evidence or invalid receipt")
    print(output)


if __name__ == "__main__":
    main()
