"""Which automatic general Full proofs the ledger counts, from the origin records of hosted runs (v11_sym/origin).

`general_runs.tsv` names the runs to look at, and naming a run counts nothing. A refresh of the ledger asks GitHub about
each, takes the files from that run alone and holds each record to the run and to the source. Whatever is missing,
differs or cannot be checked counts as nothing, and `general.tsv` says why. No proof is counted by another way.
`general_history.tsv` keeps each counted set with its date. A check of a pull request asks GitHub nothing: it reads
these two files.

Lean is not run here. What it said, and everything else that only the job saw, is taken on trust: see README.md.
"""
import ast
import csv
import hashlib
import io
import json
import posixpath
import re
import subprocess
import zipfile
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, fields
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any, Protocol

REPO = "vrai-lang/vrai"
WORKFLOW = ".github/workflows/f0-proofs.yml"
HOSTED = "GitHub Actions"  # the group of GitHub's own runners, which a runner that somebody registers is not in
F0 = "formal/experimental/f0"
SYM = f"{F0}/frontend/v11_sym"
CENSUS = f"{F0}/census/files.tsv"
# What makes a record and judges a proof: the job of `record:` and the audits of the root. A record counts only if these
# are at its commit what they are in this tree, so a verdict of an audit that has since been repaired does not stay
# counted.
JUDGES = (WORKFLOW, ".github/actions/f0-lean/action.yml") + tuple(f"{SYM}/{x}" for x in (
    "hosted.py", "origin/justfile", "origin/make.py", "origin/record.py", "origin/verify.py", "origin/audit.py",
    "origin/opened.py", "origin/Claimed.lean", "SymAudit.lean", "SymGeneral.lean", "SymGrammar.lean", "SymSpan.lean",
    "SymTerm.lean", "SymRead.lean")) + (
    f"{F0}/frontend/v11_cert/V11FastAudit.lean", f"{F0}/frontend/v11/V11Audit.lean",
    "formal/experimental/f0029/B0V1Inventory.lean")
JOB = re.compile(r"record \(record-(\d+)\)")
OTHER_JOBS = ("build", "summary", "scan-logs / scan")  # what else a run of `record:` runs
# `made` and `expires` are the times of the artifact, which GitHub gives.
COLUMNS = ("entry", "model", "counted", "why", "run_id", "attempt", "commit", "policy_sha256", "proof_sha256",
           "artifact_sha256", "made", "expires")
HISTORY = ("at", "total", "entry", "model", "run_id", "attempt", "commit", "policy_sha256", "proof_sha256",
           "artifact_sha256")
NONE = "no record in a listed run"
EXPIRED = "evidence expired"  # the record was counted, or may have held, and its files are gone. No proof failed
RENEW = timedelta(days=75)  # when a counted request is run again. GitHub keeps an artifact for 90 days
STAMP = r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ"
Key = tuple[str, str]


class Refused(Exception):
    """Why something counts as nothing."""


class Expired(Refused):
    """GitHub no longer has the files."""


def need(ok: bool, why: str) -> None:
    if not ok:
        raise Refused(why)


@dataclass(frozen=True)
class Run:
    run_id: int
    attempt: int


@dataclass(frozen=True)
class Record:
    """The fields of origin.json."""
    commit: str
    run_id: str
    run_attempt: str
    receipts: str
    entry: str
    model: str
    graph_sha256: str
    policy_sha256: str
    outcome: str
    scope: str
    constraints: list
    pinned: str
    audit_passed: bool
    proof_sha256: str
    form_general: bool


@dataclass(frozen=True)
class Evidence:
    """A record that holds, and the artifact that has it."""
    record: Record
    artifact_sha256: str
    made: str
    expires: str


# The type that each field has. `int` is no `bool` here, so they are compared and not tested by `isinstance`.
TYPES = {f.name: (f.type,) for f in fields(Record)}


class GitHub(Protocol):
    def json(self, path: str) -> dict[str, Any]: ...

    def zipped(self, artifact: int) -> bytes: ...


class GhCli:
    """GitHub's API for this repository, by `gh`."""

    def ask(self, path: str) -> bytes:
        try:
            done = subprocess.run(["gh", "api", f"repos/{REPO}/{path}"], capture_output=True, timeout=600,
                                  stdin=subprocess.DEVNULL)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Refused(f"GitHub cannot be asked: {type(e).__name__}") from e
        error = " ".join(done.stderr.decode(errors="replace").split())[:200]
        need(done.returncode == 0, f"GitHub does not give {path}: {error}")
        return done.stdout

    def json(self, path: str) -> dict[str, Any]:
        return json.loads(self.ask(path))

    def zipped(self, artifact: int) -> bytes:
        return self.ask(f"actions/artifacts/{artifact}/zip")


@dataclass(frozen=True)
class Tree:
    """The repository that the ledger is in."""
    root: Path

    def here(self, path: str) -> bytes:
        need((self.root / path).is_file(), f"this tree has no {path}")
        return (self.root / path).read_bytes()

    def at(self, commit: str, path: str) -> bytes:
        # A replaced object would give other files under the name of the commit.
        done = subprocess.run(["git", "--no-replace-objects", "show", f"{commit}:{path}"], cwd=self.root,
                              capture_output=True)
        need(done.returncode == 0, f"this clone has no {path} at {commit[:12]}")
        return done.stdout

    def on_mainline(self, commit: str) -> bool:
        """Whether main itself was at this commit. A commit of a branch that was merged later is only an ancestor."""
        done = subprocess.run(["git", "--no-replace-objects", "rev-list", "--first-parent", "refs/remotes/origin/main"],
                              cwd=self.root, capture_output=True, text=True)
        need(done.returncode == 0, "this clone has no origin/main")
        return commit in done.stdout.split()


def listed(text: str) -> list[Run]:
    """The runs of general_runs.tsv. A list that cannot be read stops the ledger."""
    lines = text.splitlines()
    if not lines or lines[0] != "run_id\tattempt":
        raise SystemExit("general_runs.tsv does not start with its columns, run_id and attempt")
    runs = []
    for line in lines[1:]:
        found = re.fullmatch(r"([1-9][0-9]*)\t([1-9][0-9]*)", line)
        if not found:
            raise SystemExit(f"general_runs.tsv has a line that names no run: {line!r}")
        runs.append(Run(int(found[1]), int(found[2])))
    if len({r.run_id for r in runs}) != len(runs):
        raise SystemExit("general_runs.tsv names a run twice")
    return runs


def every(github: GitHub, path: str, name: str) -> list[dict[str, Any]]:
    """All items of a list that the API gives in pages."""
    found: list[dict[str, Any]] = []
    for page in range(1, 100):
        items = github.json(f"{path}?per_page=100&page={page}")[name]
        found += items
        if len(items) < 100:
            return found
    raise Refused(f"{path} does not end")


def literal(source: bytes, name: str) -> Any:
    """The value that a Python file gives this name, read without running the file."""
    for node in ast.parse(source).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return ast.literal_eval(node.value)
    raise Refused(f"there is no {name} to read")


def policy_of(tree: Tree, commit: str) -> str:
    """`policy.DIGEST` of a commit, computed again from its files."""
    h = hashlib.sha256()
    for name in literal(tree.at(commit, f"{SYM}/auto/policy.py"), "DECIDES"):
        h.update(f"{name}\0".encode() + tree.at(commit, posixpath.normpath(f"{SYM}/{name}")) + b"\0")
    return h.hexdigest()


@dataclass(frozen=True)
class Checked:
    """A run that may be read, with what the source says at its commit."""
    run: Run
    commit: str
    policy: str
    audit: tuple[str, ...]  # the lines of an audit that passes
    jobs: list[int]  # the numbers of the record jobs


def checked(run: Run, tree: Tree, github: GitHub) -> Checked:
    """The run is one of the workflow, of a commit of main, on GitHub's runners, and it succeeded."""
    at = f"actions/runs/{run.run_id}/attempts/{run.attempt}"
    said = github.json(at)
    need((said.get("id"), said.get("run_attempt")) == (run.run_id, run.attempt), "GitHub answers about another run")
    for which in ("repository", "head_repository"):
        need((said.get(which) or {}).get("full_name") == REPO, f"the {which} of the run is not {REPO}")
    need(said.get("path") == WORKFLOW, f"a run of {said.get('path')}, not of {WORKFLOW}")
    need(said.get("event") == "workflow_dispatch", f"the run was started by {said.get('event')}")
    need(said.get("head_branch") == "main", f"the run is of {said.get('head_branch')}, not of main")
    need((said.get("status"), said.get("conclusion")) == ("completed", "success"),
         f"the run did not succeed: {said.get('status')}, {said.get('conclusion')}")
    commit = said.get("head_sha", "")
    need(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "the run has no commit")
    # `ahead`: main is ahead of the commit, which it therefore contains.
    on_main = github.json(f"compare/{commit}...main").get("status")
    need(on_main in ("ahead", "identical"), f"the commit {commit[:12]} is not on main: {on_main}")
    need(tree.on_mainline(commit), f"the commit {commit[:12]} is not on the first-parent history of origin/main")
    jobs = []
    for job in every(github, f"{at}/jobs", "jobs"):
        if job["conclusion"] == "skipped":
            continue
        record = JOB.fullmatch(job["name"])
        need(bool(record) or job["name"] in OTHER_JOBS,
             f"the run is not of record: alone, it has the job {job['name']!r}")
        need(job["conclusion"] == "success", f"the job {job['name']} did not succeed")
        need(job["runner_group_name"] == HOSTED, f"the job {job['name']} did not run on a runner of GitHub")
        if record:
            jobs.append(int(record[1]))
    need(bool(jobs), "the run has no job of record:")
    for path in JUDGES:
        need(tree.here(path) == tree.at(commit, path), f"{path} has changed since the commit of the run")
    audit = literal(tree.here(f"{SYM}/synthesis/synth.py"), "AUDIT")  # what is asked today, not at the commit
    return Checked(run, commit, policy_of(tree, commit), audit, sorted(jobs))


def artifact_of(found: Checked, job: int, artifacts: list[dict[str, Any]],
                github: GitHub) -> tuple[zipfile.ZipFile, str, str, str]:
    """The files of a record job: from this run, and with the digest that GitHub has for them. Beside them that digest
    and the times of the artifact."""
    name = f"f0-result-record-{job}"
    mine = [a for a in artifacts if a["name"] == name]
    need(len(mine) == 1, f"the run has {len(mine)} artifacts {name}")
    one = mine[0]
    if one["expired"]:
        raise Expired(f"{EXPIRED}: the artifact {name}")
    made, expires = one["created_at"], one["expires_at"]
    need(all(re.fullmatch(STAMP, str(x)) for x in (made, expires)), f"the artifact {name} has no times")
    of = one["workflow_run"]
    need((of["id"], of["head_sha"]) == (found.run.run_id, found.commit), f"the artifact {name} is of another run")
    data = github.zipped(one["id"])
    digest = hashlib.sha256(data).hexdigest()
    need(one.get("digest") == f"sha256:{digest}",
         f"the artifact {name} does not have the digest that GitHub has for it")
    try:
        return zipfile.ZipFile(io.BytesIO(data)), digest, made, expires
    except zipfile.BadZipFile as e:
        raise Refused(f"the artifact {name} is no zip file") from e


def member(files: zipfile.ZipFile, path: str) -> bytes:
    need(path in files.namelist(), f"the artifact has no {path}")
    return files.read(path)


def requests_of(files: zipfile.ZipFile) -> list[tuple[str, str, str]]:
    """The lines of records.tsv: the request, the verdict of its job and why."""
    lines = member(files, "out/records.tsv").decode().splitlines()
    need(bool(lines) and lines[0] == "request\tverdict\twhy", "records.tsv does not start with its columns")
    found = []
    for line in lines[1:]:
        cells = line.split("\t")
        need(len(cells) == 3 and bool(re.fullmatch(r"record:[^:]+::\w+", cells[0])),
             f"records.tsv has the line {line[:100]!r}")
        found.append((cells[0], cells[1], cells[2]))
    return found


def parsed(data: bytes) -> Record:
    def once(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        names = [k for k, _ in pairs]
        twice = sorted({k for k in names if names.count(k) > 1})
        need(not twice, f"a field is there twice: {twice}")
        return dict(pairs)

    try:
        found = json.loads(data.decode(), object_pairs_hook=once)
    except ValueError as e:
        raise Refused(f"the record is no JSON: {e}") from e
    need(isinstance(found, dict), "the record is no object")
    need(not (missing := TYPES.keys() - found.keys()), f"missing fields: {sorted(missing)}")
    need(not (unknown := found.keys() - TYPES.keys()), f"unknown fields: {sorted(unknown)}")
    for name, types in TYPES.items():
        need(type(found[name]) in types, f"{name} has another type: {found[name]!r}"[:200])
    return Record(**found)


def answer(log: str, word: str) -> dict[str, Any]:
    """The one line of a log of Lean that answers with this word."""
    found = re.findall(rf"^(?:.*: )?{word} (\{{.*\}})$", log, re.M)
    need(len(found) == 1, f"the log has {len(found)} answers {word}")
    return json.loads(found[0])


def place_of(item: str) -> str:
    """Where the artifact has the files of a request, as `name_of` in origin/record.py."""
    return "out/" + item.removeprefix("record:").replace("::", "+").replace("/", "+")


def held(item: str, verdict: str, why: str, files: zipfile.ZipFile, found: Checked, tree: Tree) -> Record:
    """The record of a request, if all of it holds."""
    need(verdict == "verified", f"the job withheld it: {why}")
    place = place_of(item)
    text = member(files, f"{place}/verified.json")
    need(text == member(files, f"{place}/own/origin.json"), "verified.json is not the record of the request")
    record = parsed(text)
    for name, want in (("commit", found.commit), ("run_id", str(found.run.run_id)),
                       ("run_attempt", str(found.run.attempt)), ("receipts", "off"), ("outcome", "safe"),
                       ("scope", "full"), ("constraints", []), ("pinned", "no"), ("audit_passed", True),
                       ("form_general", True), ("policy_sha256", found.policy)):
        said = getattr(record, name)
        need(said == want, f"{name} is {said!r}, and it has to be {want!r}"[:300])
    need(f"record:{record.entry}::{record.model}" == item, f"the record is of {record.entry}::{record.model}"[:200])
    need(bool(re.fullmatch(r"[0-9a-f]{64}", record.proof_sha256)), "proof_sha256 is no digest")
    # The source. The census pins each entry and its graph with all imports, and has its own checks against the sources.
    # The graph has to be the one of the commit that ran and still the one of this tree.
    for where, text in (("this tree", tree.here(CENSUS)), ("the commit of the run", tree.at(found.commit, CENSUS))):
        pins = {r["entry"]: r for r in csv.DictReader(io.StringIO(text.decode()), delimiter="\t")}
        need(record.entry in pins, f"the census of {where} does not have the source")
        need(record.graph_sha256 == pins[record.entry]["graph_sha256"],
             f"another graph than the census of {where} has for this source")
        if where == "this tree":
            need(hashlib.sha256(tree.here(record.entry)).hexdigest() == pins[record.entry]["source_sha256"],
                 "the source is not the one that the census pins")
    graph = member(files, f"{place}/again/graph.json")
    need(hashlib.sha256(graph).hexdigest() == record.graph_sha256,
         "the graph of the artifact is not that of the record")
    for source in json.loads(graph)["files"]:  # the entry and all that it imports
        path = source["path"]
        need(tree.here(path) == tree.at(found.commit, path),
             f"{path}, a source of the graph, has changed since the commit of the run")
    # What Lean said when the job verified the record.
    said = member(files, f"{place}/again/Said.log").decode()
    claim = answer(said, "CLAIM")
    need((claim.get("scope"), claim.get("constraints")) == (record.scope, record.constraints),
         f"the log of the claim says {claim.get('scope')} and {claim.get('constraints')}"[:200])
    need(all(line in said.splitlines() for line in found.audit),
         "the log does not show that the audit of the root passed")
    form = answer(member(files, f"{place}/again/Form.log").decode(), "GENERALITY")
    need(form.get("form_general") is True, "the log of the form does not say that it is general")
    return record


def one_run(run: Run, tree: Tree, github: GitHub) -> tuple[list[tuple[str, Evidence | str]], str]:
    """Each request of a run with its evidence, or why it counts as nothing. Beside them why files of the run are
    gone, if any are."""
    found = checked(run, tree, github)
    artifacts = every(github, f"actions/runs/{run.run_id}/artifacts", "artifacts")
    taken: list[tuple[str, Evidence | str]] = []
    gone = ""
    for job in found.jobs:
        try:
            files, digest, made, expires = artifact_of(found, job, artifacts, github)
        except Expired as e:
            gone = str(e)
            continue
        for item, verdict, why in requests_of(files):
            try:
                taken.append((item, Evidence(held(item, verdict, why, files, found, tree), digest, made, expires)))
            except (Refused, UnicodeDecodeError, ValueError) as e:
                taken.append((item, str(e)))
    return taken, gone


def row(key: Key, why: str, run: Run | None = None, evidence: Evidence | None = None) -> dict[str, str]:
    said = dict.fromkeys(COLUMNS, "-") | dict(entry=key[0], model=key[1], counted="no", why=" ".join(why.split()))
    if run:
        said |= dict(run_id=str(run.run_id), attempt=str(run.attempt))
    if evidence:
        record = evidence.record
        said |= dict(counted="yes", why="-", commit=record.commit, policy_sha256=record.policy_sha256,
                     proof_sha256=record.proof_sha256, artifact_sha256=evidence.artifact_sha256, made=evidence.made,
                     expires=evidence.expires)
    return said


def counted(runs: list[Run], census: Mapping[Key, Mapping[str, str]], tree: Tree, github: GitHub,
            before: Sequence[Mapping[str, str]], now: str) -> list[dict[str, str]]:
    """A row for each identity of `census`, the rows of coverage.tsv, then one for each request or run beside them.
    `before` are the rows of the last general.tsv. It can only say which rows had evidence that is gone now, and it
    counts nothing."""
    good: dict[Key, tuple[Run, Evidence]] = {}
    refused: dict[Key, tuple[Run, str]] = {}
    expired: dict[Key, dict[str, str]] = {}
    lost: dict[Key, tuple[Run, str]] = {}
    beside = []
    for run in runs:
        had = [r for r in before if (r["run_id"], r["attempt"]) == (str(run.run_id), str(run.attempt))
               and (r["counted"] == "yes" or r["why"] == EXPIRED) and (r["entry"], r["model"]) in census]
        # Once the time of every file is past, there is nothing left to ask GitHub about.
        if had and all(r["expires"] <= now for r in had):
            expired |= {(r["entry"], r["model"]): dict(r) | dict(counted="no", why=EXPIRED) for r in had}
            continue
        try:
            taken, gone = one_run(run, tree, github)
        except (Refused, KeyError, TypeError, ValueError, SyntaxError, zipfile.BadZipFile) as e:
            why = str(e) if isinstance(e, Refused) else f"cannot be read: {type(e).__name__} {e}"
            beside.append(row(("-", "-"), f"the whole run: {why}", run))
            for r in had:
                key = (r["entry"], r["model"])
                if r["expires"] <= now:
                    expired[key] = dict(r) | dict(counted="no", why=EXPIRED)
                else:
                    lost[key] = (run, f"the whole run: {why}")
            continue
        seen = set()
        for item, said in taken:
            entry, _, model = item.removeprefix("record:").rpartition("::")
            key = (entry, model)
            seen.add(key)
            if key not in census:
                beside.append(row(key, "not a model of the census" if isinstance(said, Evidence) else
                                  f"not a model of the census, and {said}", run))
            elif isinstance(said, str):
                refused.setdefault(key, (run, said))
            elif census[key]["outcome"] == "violation" or census[key]["cli"] == "refuted":
                refused.setdefault(key, (run, "the ledger has a violation or a refutation of this model"))
            elif key not in good or said.expires > good[key][1].expires:  # the newest of two runs
                good[key] = (run, said)
        if gone:
            left = [r for r in had if (r["entry"], r["model"]) not in seen]
            expired |= {(r["entry"], r["model"]): dict(r) | dict(counted="no", why=EXPIRED) for r in left}
            if not left:
                beside.append(row(("-", "-"), gone, run))
    policies = sorted({evidence.record.policy_sha256 for _, evidence in good.values()})
    if len(policies) > 1:
        named = " and ".join(x[:12] for x in policies)
        why = f"the records are of {len(policies)} policies, {named}, and a count is of one"
        refused |= {key: (run, why) for key, (run, _) in good.items()}
        good = {}
    rows = []
    for key in census:
        if key in good:
            rows.append(row(key, "-", *good[key]))
        elif key in refused:
            rows.append(row(key, refused[key][1], refused[key][0]))
        elif key in expired:
            rows.append(expired[key])
        else:
            run, why = lost.get(key, (None, NONE))
            rows.append(row(key, why, run))
    return rows + beside


def written(rows: Sequence[Mapping[str, str]], columns: tuple[str, ...] = COLUMNS) -> str:
    text = io.StringIO()
    writer = csv.DictWriter(text, columns, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return text.getvalue()


def read(text: str, columns: tuple[str, ...], name: str) -> list[dict[str, str]]:
    """The rows of a table that `written` wrote. Any other text stops the ledger."""
    rows = list(csv.DictReader(io.StringIO(text), delimiter="\t"))
    if written(rows, columns) != text or any(None in r.values() for r in rows):
        raise SystemExit(f"{name} is not a table of {', '.join(columns)}")
    return rows


def snapshot(rows: Sequence[Mapping[str, str]]) -> list[dict[str, str]]:
    """The counted set as general_history.tsv keeps it, without its date."""
    kept = HISTORY[2:]
    found = [{k: r[k] for k in kept} for r in rows if r["counted"] == "yes"]
    return [dict(total=str(len(found))) | one for one in found or [dict.fromkeys(kept, "-")]]


def history(text: str, rows: Sequence[Mapping[str, str]], now: str) -> str:
    """general_history.tsv with the counted set of `rows`, which is added only if it differs from the last one."""
    had = read(text, HISTORY, "general_history.tsv")
    last = [{k: v for k, v in r.items() if k != "at"} for r in had if r["at"] == had[-1]["at"]]
    now_counted = snapshot(rows)
    return text if now_counted == last else written(had + [dict(at=now) | r for r in now_counted], HISTORY)


def committed(text: str, past: str, census: Mapping[Key, Mapping[str, str]],
              runs: list[Run]) -> list[dict[str, str]]:
    """The rows of general.tsv, as far as they can be held to what the repository has, without asking GitHub. A row
    that was written by hand can pass this: `merge.py verify` finds it."""
    rows = read(text, COLUMNS, "general.tsv")

    def must(ok: bool, why: str) -> None:
        if not ok:
            raise SystemExit(f"general.tsv: {why}")

    must([(r["entry"], r["model"]) for r in rows[:len(census)]] == list(census),
         "its first rows are not the identities of the census")
    must(all(r["counted"] in ("yes", "no") for r in rows), "a row is neither counted nor not")
    must(all(r["counted"] == "no" for r in rows[len(census):]), "a row beside the census is counted")
    names = {(str(r.run_id), str(r.attempt)) for r in runs}
    for r in rows[:len(census)]:
        if r["counted"] == "no":
            continue
        key = (r["entry"], r["model"])
        must((r["run_id"], r["attempt"]) in names, f"{key} is counted from a run that is not listed")
        must(census[key]["outcome"] != "violation" and census[key]["cli"] != "refuted",
             f"{key} is counted, and the ledger has a violation or a refutation of it")
        must(bool(re.fullmatch(r"[0-9a-f]{40}", r["commit"])) and all(
            re.fullmatch(r"[0-9a-f]{64}", r[k]) for k in ("policy_sha256", "proof_sha256", "artifact_sha256"))
             and all(re.fullmatch(STAMP, r[k]) for k in ("made", "expires")), f"{key} is counted without its evidence")
    must(len({r["policy_sha256"] for r in rows if r["counted"] == "yes"}) <= 1, "it counts two policies")
    had = read(past, HISTORY, "general_history.tsv")
    last = [{k: v for k, v in r.items() if k != "at"} for r in had if r["at"] == had[-1]["at"]]
    must(snapshot(rows) == last, "the counted set is not the last one of general_history.tsv")
    return rows


def due(rows: Sequence[Mapping[str, str]], now: str) -> list[str]:
    """The counted requests that are to be run again, as a run takes them."""
    def of(stamp: str) -> datetime:
        return datetime.fromisoformat(stamp)

    return [f"record:{r['entry']}::{r['model']}" for r in rows
            if r["counted"] == "yes" and of(now) - of(r["made"]) >= RENEW]


def summary(rows: Sequence[Mapping[str, str]], now: str) -> list[str]:
    """What is printed. A row whose evidence has expired since the last refresh is no proof any more."""
    proofs = sum(r["counted"] == "yes" and r["expires"] > now for r in rows)
    past = [r for r in rows if r["why"] == EXPIRED or r["counted"] == "yes" and r["expires"] <= now]
    failed = Counter(r["why"] for r in rows if r["counted"] == "no" and r["why"] != EXPIRED)
    return [f"HEADLINE automatic general Full proofs: {proofs}", f"{EXPIRED}: {len(past)}",
            f"not counted {dict(failed)}", f"counted and due a re-run: {len(due(rows, now))}"]
