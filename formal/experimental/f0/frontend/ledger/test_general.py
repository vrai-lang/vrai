"""Each way a record can be wrong or forged is refused. Run with `just hosted-test`.

The files in fixtures/origin-51798036108 are those of the hosted run 51798036108 of record:, a run of a branch at a
commit without the audit of the form, with what GitHub answered about it. None of its records may be counted. The case
that has to be counted is made from its record of two_phase: in a repository of its own, the commit, the run and the
policy are those of the test, form_general is true and the log of the form is written here. No hosted run has made such
a record yet. GitHub is the one thing that is played.
"""
import copy
import hashlib
import io
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile
from collections.abc import Callable
from unittest import mock
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
REAL = HERE / "fixtures/origin-51798036108"
g = runpy.run_path(str(HERE / "general.py"))
API = json.loads((REAL / "api.json").read_text())
ORIGIN = json.loads((REAL / "two_phase/origin.json").read_text())
GRAPH = (REAL / "two_phase/graph.json").read_bytes()
ENTRY, MODEL = ORIGIN["entry"], ORIGIN["model"]
KEY = (ENTRY, MODEL)
ITEM = f"record:{ENTRY}::{MODEL}"
PLACE = "out/spock_specs_two_phase.spock_three_rms"
RUN = API["run"]["id"]
FORM_LOG = 'Form.lean:4:0: info: GENERALITY {"verdict":"general","form_general":true,"reasons":[]}\n'
ROW = dict(outcome="safe", cli="verified-full")
# What the policy of a commit reads, from the policy of this tree.
DECIDES = g["literal"]((ROOT / g["SYM"] / "auto/policy.py").read_bytes(), "DECIDES")


def git(at: Path, *words: str) -> str:
    fixed = ["-c", "user.name=test", "-c", "user.email=test@invalid", "-c", "commit.gpgsign=false"]
    return subprocess.run(["git", *fixed, *words], cwd=at, check=True, capture_output=True, text=True).stdout.strip()


def put(at: Path, path: str, data: bytes) -> None:
    (at / path).parent.mkdir(parents=True, exist_ok=True)
    (at / path).write_bytes(data)


def repository(at: Path) -> str:
    """A repository with what the ledger reads at a commit and in its tree. Gives the commit."""
    git(at, "init", "-q")
    policy = [f"{g['SYM']}/{x}" for x in ("auto/policy.py", "synthesis/synth.py")]
    policy += [str((at / g["SYM"] / name).resolve().relative_to(at.resolve())) for name in DECIDES]
    for path in (*policy, *g["JUDGES"]):
        # The audit of the form is not in every tree yet. A file that stands for it is enough here.
        put(at, path, (ROOT / path).read_bytes() if (ROOT / path).is_file() else f"-- {path}\n".encode())
    source = (ROOT / ENTRY).read_bytes()
    put(at, ENTRY, source)
    put(at, g["CENSUS"], ("entry\tmodels\tsource_sha256\tgraph_sha256\n"
                          f"{ENTRY}\t1\t{hashlib.sha256(source).hexdigest()}\t{ORIGIN['graph_sha256']}\n").encode())
    git(at, "add", "-A")
    git(at, "commit", "-qm", "a commit of main")
    return git(at, "rev-parse", "HEAD")


class Played:
    """GitHub's answers. What is not there is not given."""

    def __init__(self) -> None:
        self.said: dict[str, Any] = {}
        self.zips: dict[int, bytes] = {}

    def json(self, path: str) -> dict[str, Any]:
        path = path.partition("?")[0]
        if path not in self.said:
            raise g["Refused"](f"GitHub does not give {path}")
        return copy.deepcopy(self.said[path])

    def zipped(self, artifact: int) -> bytes:
        if artifact not in self.zips:
            raise g["Refused"]("GitHub does not give the artifact")
        return self.zips[artifact]


def zipped(files: dict[str, bytes]) -> bytes:
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w") as z:
        for name, data in files.items():
            z.writestr(name, data)
    return out.getvalue()


class Bench(unittest.TestCase):
    """A run that holds. Each test changes one thing."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.dir = tempfile.TemporaryDirectory()
        cls.at = Path(cls.dir.name).resolve()
        cls.commit = repository(cls.at)
        cls.tree = g["Tree"](cls.at)
        cls.policy = g["policy_of"](cls.tree, cls.commit)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.dir.cleanup()

    def setUp(self) -> None:
        self.listed = RUN  # the run that the answers are about
        self.record = ORIGIN | dict(commit=self.commit, policy_sha256=self.policy, form_general=True)
        said = (REAL / "two_phase/Said.log").read_bytes()
        self.files = {f"{PLACE}/again/graph.json": GRAPH, f"{PLACE}/again/Said.log": said,
                      f"{PLACE}/again/Form.log": FORM_LOG.encode(),
                      "out/records.tsv": f"request\tverdict\twhy\n{ITEM}\tverified\t-\n".encode()}
        self.api = copy.deepcopy(API)
        self.api["run"]["head_sha"] = self.commit
        self.api["compare"]["status"] = "ahead"
        for a in self.api["artifacts"]:
            a["workflow_run"]["head_sha"] = self.commit

    def github(self, sealed: Callable[[Played], Any] = lambda played: None) -> Played:
        """The answers of GitHub about this run. `sealed` changes them after the digest was taken."""
        text = json.dumps(self.record).encode()
        files = {f"{PLACE}/verified.json": text, f"{PLACE}/own/origin.json": text} | self.files
        # A record of another model lies where its job puts that request.
        place = f"out/spock_specs_two_phase.spock_{self.record.get('model', MODEL)}" if self.listed != RUN else PLACE
        data = zipped({k.replace(PLACE, place): v for k, v in files.items() if v is not None})
        played = Played()
        run = self.listed
        at = f"actions/runs/{run}/attempts/1"
        artifacts = self.api["artifacts"]
        for a in artifacts:
            if a["name"] == "f0-result-record-0":
                a["digest"] = f"sha256:{hashlib.sha256(data).hexdigest()}"
                played.zips[a["id"]] = data
        played.said = {at: self.api["run"], f"{at}/jobs": dict(jobs=self.api["jobs"]),
                       f"actions/runs/{run}/artifacts": dict(artifacts=artifacts),
                       f"compare/{self.api['run']['head_sha']}...main": self.api["compare"]}
        played.said = copy.deepcopy(played.said)
        sealed(played)
        return played

    def rows(self, played: Played | None = None, census: dict | None = None) -> list[dict[str, str]]:
        return g["counted"]([g["Run"](RUN, 1)], census or {KEY: ROW}, self.tree, played or self.github())

    def refuses(self, why: str, played: Played | None = None, census: dict | None = None) -> None:
        rows = self.rows(played, census)
        self.assertNotIn("yes", [r["counted"] for r in rows])
        self.assertTrue(any(why in r["why"] for r in rows), f"{why!r} is not among {[r['why'] for r in rows]}")


class Holds(Bench):
    def test_a_record_that_holds_is_counted_once(self) -> None:
        self.assertEqual(self.rows(), [dict(
            entry=ENTRY, model=MODEL, counted="yes", why="-", run_id=str(RUN), attempt="1", commit=self.commit,
            policy_sha256=self.policy, proof_sha256=ORIGIN["proof_sha256"])])

    def test_no_listed_run_counts_nothing(self) -> None:
        rows = g["counted"]([], {KEY: ROW}, self.tree, Played())
        self.assertEqual([(r["counted"], r["why"]) for r in rows], [("no", g["NONE"])])


class OfTheRun(Bench):
    def test_the_run_is_of_the_workflow_of_this_repository_and_succeeded(self) -> None:
        for why, change in (
                ("another run", dict(id=RUN + 1)), ("another run", dict(run_attempt=2)),
                ("the repository of the run", dict(repository=dict(full_name="else/vrai"))),
                ("the head_repository of the run", dict(head_repository=dict(full_name="else/vrai"))),
                ("the head_repository of the run", dict(head_repository=None)),
                ("not of .github/workflows/f0-proofs.yml", dict(path=".github/workflows/other.yml")),
                ("started by push", dict(event="push")), ("did not succeed", dict(conclusion="failure")),
                ("did not succeed", dict(status="in_progress", conclusion=None)),
                ("has no commit", dict(head_sha="main"))):
            with self.subTest(change=change):
                self.setUp()
                self.api["run"] |= change
                self.refuses(why)

    def test_the_commit_is_on_main(self) -> None:
        for status in ("diverged", "behind"):
            with self.subTest(status=status):
                self.setUp()
                self.api["compare"]["status"] = status
                self.refuses("is not on main")

    def test_the_jobs_are_those_of_record_alone_on_runners_of_github(self) -> None:
        def jobs(job: str, change: dict[str, object]) -> None:
            next(j for j in self.api["jobs"] if j["name"] == job).update(change)

        for why, name, change in (
                ("not of record: alone", "prove (${{ matrix.id }})", dict(conclusion="success")),
                ("did not succeed", "record (record-0)", dict(conclusion="failure")),
                ("did not run on a runner of GitHub", "record (record-0)", dict(runner_group_name="Default")),
                ("did not run on a runner of GitHub", "build", dict(runner_group_name=None)),
                ("no job of record:", "record (record-0)", dict(conclusion="skipped")),
                ("the run has 0 artifacts f0-result-record-7", "record (record-0)", dict(name="record (record-7)"))):
            with self.subTest(why=why, name=name):
                self.setUp()
                jobs(name, change)
                self.refuses(why)

    def test_the_artifact_is_that_of_the_run_and_has_its_digest(self) -> None:
        mine = lambda: next(a for a in self.api["artifacts"] if a["name"] == "f0-result-record-0")
        for why, change in (
                ("has expired", lambda: mine().update(expired=True)),
                ("is of another run", lambda: mine()["workflow_run"].update(id=RUN + 1)),
                ("is of another run", lambda: mine()["workflow_run"].update(head_sha="0" * 40)),
                ("artifacts f0-result-record-0", lambda: self.api["artifacts"].append(dict(mine())))):
            with self.subTest(why=why):
                self.setUp()
                change()
                self.refuses(why)
        self.setUp()
        identity = mine()["id"]
        other = zipped({"out/records.tsv": b"request\tverdict\twhy\n"})
        self.refuses("does not have the digest", self.github(lambda p: p.zips.update({identity: other})))
        self.refuses("does not give the artifact", self.github(lambda p: p.zips.clear()))

        def no_zip(played: Played) -> None:
            played.zips[identity] = b"not a zip"
            played.said[f"actions/runs/{RUN}/artifacts"]["artifacts"][0]["digest"] = \
                f"sha256:{hashlib.sha256(b'not a zip').hexdigest()}"

        self.refuses("is no zip file", self.github(no_zip))

    def test_what_github_does_not_give_counts_as_nothing(self) -> None:
        self.refuses("GitHub does not give", self.github(lambda p: p.said.clear()))

    def test_the_files_that_judge_are_those_of_this_tree(self) -> None:
        for path in (f"{g['SYM']}/origin/verify.py", f"{g['SYM']}/SymGeneral.lean"):
            for why, change in (("has changed since the commit", lambda p: p.write_bytes(p.read_bytes() + b"\n")),
                                ("this tree has no", lambda p: p.unlink())):
                with self.subTest(path=path, why=why):
                    file = self.at / path
                    kept = file.read_bytes()
                    try:
                        change(file)
                        self.refuses(why)
                    finally:
                        file.write_bytes(kept)

    def test_records_tsv_is_the_list_of_the_job(self) -> None:
        for why, said in (("the artifact has no out/records.tsv", None),
                          ("does not start with its columns", b"request\n"),
                          ("records.tsv has the line", b"request\tverdict\twhy\nauto:a::b\tverified\t-\n"),
                          ("cannot be read", b"\xff")):
            with self.subTest(why=why):
                self.files["out/records.tsv"] = said
                self.refuses(why)


class OfTheRecord(Bench):
    def test_each_field_that_is_missing_or_one_too_many(self) -> None:
        for name in ORIGIN:
            with self.subTest(name=name):
                self.setUp()
                del self.record[name]
                self.refuses(f"missing fields: ['{name}']")
        self.setUp()
        self.record["credit"] = True
        self.refuses("unknown fields: ['credit']")

    def test_each_field_with_another_value_or_type(self) -> None:
        zeros = "0" * 64
        for name, value in (
                ("commit", "0" * 40), ("run_id", str(RUN + 1)), ("run_attempt", "2"), ("receipts", "lane"),
                ("outcome", "open"), ("outcome", "violation"), ("scope", "projected"),
                ("constraints", ["{ fst := \"constraints\", snd := 4 }"]), ("pinned", "yes"), ("audit_passed", False),
                ("form_general", False), ("form_general", None), ("policy_sha256", zeros)):
            with self.subTest(name=name, value=value):
                self.setUp()
                self.record[name] = value
                self.refuses(f"{name} is {value!r}"[:80])
        for name, value in (("audit_passed", "true"), ("audit_passed", 1), ("form_general", "true"),
                            ("form_general", 1), ("run_id", RUN), ("constraints", None), ("constraints", "[]")):
            with self.subTest(name=name, value=value):
                self.setUp()
                self.record[name] = value
                self.refuses(f"{name} has another type")
        for why, change in (("the record is of", dict(model="other")),
                            ("the record is of", dict(entry="spock/x.spock")),
                            ("another graph than the census", dict(graph_sha256=zeros)),
                            ("proof_sha256 is no digest", dict(proof_sha256="proved"))):
            with self.subTest(why=why, change=change):
                self.setUp()
                self.record |= change
                self.refuses(why)

    def test_the_text_of_the_record(self) -> None:
        text = json.dumps(self.record).encode()
        for why, said in (("a field is there twice: ['scope']", text.replace(b"{", b'{"scope": "projected",', 1)),
                          ("the record is no JSON", text[:-9]), ("the record is no object", b"[]")):
            with self.subTest(why=why):
                self.files |= {f"{PLACE}/verified.json": said, f"{PLACE}/own/origin.json": said}
                self.refuses(why)

    def test_only_what_the_job_verified(self) -> None:
        self.files["out/records.tsv"] = f"request\tverdict\twhy\n{ITEM}\twithheld\ttrace: opened a hint\n".encode()
        self.refuses("the job withheld it: trace: opened a hint")
        self.setUp()
        self.files[f"{PLACE}/verified.json"] = None
        self.refuses(f"the artifact has no {PLACE}/verified.json")
        self.setUp()
        self.files[f"{PLACE}/own/origin.json"] = json.dumps(self.record | dict(scope="projected")).encode()
        self.refuses("verified.json is not the record of the request")

    def test_the_graph_and_the_logs_say_the_same(self) -> None:
        said = (REAL / "two_phase/Said.log").read_text()
        projected = said.replace('"scope":"full"', '"scope":"projected"')
        constrained = said.replace('"constraints":[]', '"constraints":["c"]')
        unaudited = "".join(x for x in said.splitlines(keepends=True) if not x.startswith("HINTS"))
        for why, name, data in (
                ("the graph of the artifact is not", "graph.json", GRAPH + b" "),
                ("the artifact has no", "graph.json", None),
                ("the log of the claim says projected", "Said.log", projected.encode()),
                ("the log of the claim says full and ['c']", "Said.log", constrained.encode()),
                ("2 answers CLAIM", "Said.log", (said + said).encode()),
                ("does not show that the audit of the root passed", "Said.log", unaudited.encode()),
                ("the artifact has no", "Form.log", None),
                ("does not say that it is general", "Form.log", FORM_LOG.replace("true", "false").encode()),
                ("0 answers GENERALITY", "Form.log", b"error\n")):
            with self.subTest(why=why):
                self.setUp()
                self.files[f"{PLACE}/again/{name}"] = data
                self.refuses(why)

    def test_the_source_is_the_one_that_the_census_pins(self) -> None:
        for path, why in ((ENTRY, "the source is not the one that the census pins"),
                          (g["CENSUS"], "the census of this tree does not have the source")):
            with self.subTest(path=path):
                file = self.at / path
                kept = file.read_bytes()
                try:
                    file.write_bytes(kept + b"\n" if path == ENTRY else b"entry\tmodels\tsource_sha256\tgraph_sha256\n")
                    self.refuses(why)
                finally:
                    file.write_bytes(kept)


    def test_the_graph_is_that_of_the_commit_and_of_this_tree(self) -> None:
        census = self.at / g["CENSUS"]
        kept = census.read_bytes()
        other = "2" * 64
        try:
            # The source changed after the run, and the census with it.
            census.write_bytes(kept.replace(ORIGIN["graph_sha256"].encode(), other.encode()))
            self.refuses("another graph than the census of this tree")
            # The record is of the graph of this tree, and its commit pinned another.
            self.record["graph_sha256"] = other
            self.files[f"{PLACE}/again/graph.json"] = GRAPH
            self.refuses("another graph than the census of the commit of the run")
        finally:
            census.write_bytes(kept)


class OfTheCount(Bench):
    def test_only_a_model_of_the_census_that_the_ledger_does_not_contradict(self) -> None:
        self.refuses("not a model of the census", census={("spock/specs/fifo.spock", "m"): ROW})
        for row in (dict(outcome="violation", cli="refuted"), dict(outcome="safe", cli="refuted")):
            with self.subTest(row=row):
                self.refuses("a violation or a refutation", census={KEY: row})

    def second_run(self, commit: str, **record: object) -> Played:
        """The run of the test, and beside it one more of `commit` with a record that differs in `record`."""
        first = self.github()
        self.listed = RUN + 1
        policy = g["policy_of"](self.tree, commit)
        self.record |= dict(commit=commit, run_id=str(RUN + 1), policy_sha256=policy, **record)
        self.files["out/records.tsv"] = (
            f"request\tverdict\twhy\nrecord:{ENTRY}::{self.record['model']}\tverified\t-\n".encode())
        self.api["run"] |= dict(id=RUN + 1, head_sha=commit)
        for a in self.api["artifacts"]:
            a |= dict(id=a["id"] + 1, workflow_run=dict(id=RUN + 1, head_sha=commit))
        second = self.github()
        first.said |= second.said
        first.zips |= second.zips
        return first

    def of_two(self, played: Played) -> list[dict[str, str]]:
        runs = [g["Run"](RUN, 1), g["Run"](RUN + 1, 1)]
        return g["counted"](runs, {KEY: ROW, (ENTRY, "other"): ROW}, self.tree, played)

    def test_records_of_two_policies_count_as_nothing(self) -> None:
        proposer = self.at / g["SYM"] / "auto/laws.py"
        proposer.write_bytes(proposer.read_bytes() + b"# another policy\n")
        git(self.at, "commit", "-qam", "another proposer")
        rows = self.of_two(self.second_run(git(self.at, "rev-parse", "HEAD"), model="other"))
        self.assertEqual([r["counted"] for r in rows], ["no", "no"])
        self.assertTrue(all("2 policies" in r["why"] for r in rows), rows)

    def test_two_runs_of_one_policy_add_up(self) -> None:
        rows = self.of_two(self.second_run(self.commit, model="other"))
        self.assertEqual([(r["counted"], r["run_id"]) for r in rows], [("yes", str(RUN)), ("yes", str(RUN + 1))])

    def test_two_records_of_one_model_are_one_proof(self) -> None:
        rows = self.of_two(self.second_run(self.commit))
        self.assertEqual([(r["counted"], r["why"]) for r in rows], [("yes", "-"), ("no", g["NONE"])])


class Real(Bench):
    """The files of the hosted run, unchanged."""

    def test_the_run_of_a_branch_is_not_counted(self) -> None:
        played = Played()
        at = f"actions/runs/{RUN}/attempts/1"
        played.said = {at: API["run"], f"compare/{API['run']['head_sha']}...main": API["compare"]}
        self.refuses("the commit 467ad9735ede is not on main", played)

    def test_none_of_its_records_holds(self) -> None:
        """Past the checks of the run: its commit has no audit of the form, and one claim is constrained."""
        audit = g["literal"]((ROOT / g["SYM"] / "synthesis/synth.py").read_bytes(), "AUDIT")
        lines = (REAL / "records.tsv").read_text().splitlines()[1:]
        self.assertEqual(len(lines), 3)
        for line, name in zip(lines, ("lease", "two_phase", "fifo")):
            item, verdict, why = line.split("\t")
            record = (REAL / name / "origin.json").read_bytes()
            said = json.loads(record)
            found = g["Checked"](g["Run"](RUN, 1), API["run"]["head_sha"], said["policy_sha256"], audit, [0])
            place = "out/" + item.removeprefix("record:").replace("::", "_").replace("/", "_")
            files = zipfile.ZipFile(io.BytesIO(zipped({
                f"{place}/verified.json": record, f"{place}/own/origin.json": record,
                f"{place}/again/Said.log": (REAL / name / "Said.log").read_bytes()})))
            with self.subTest(name=name):
                with self.assertRaisesRegex(g["Refused"], "the job withheld it"):
                    g["held"](item, verdict, why, files, found, self.tree)
                # Even called verified, the record does not hold.
                expected = "constraints is" if name == "fifo" else "form_general is None"
                with self.assertRaisesRegex(g["Refused"], expected):
                    g["held"](item, "verified", "-", files, found, self.tree)


class Boundary(Bench):
    """The two programs that the ledger asks: `git` for the source at a commit, and `gh` for GitHub."""

    def test_a_commit_that_this_clone_does_not_have_gives_nothing(self) -> None:
        with self.assertRaisesRegex(g["Refused"], "this clone has no census.tsv at 000000000000"):
            self.tree.at("0" * 40, "census.tsv")

    def test_gh_is_asked_about_this_repository_and_its_failure_gives_nothing(self) -> None:
        for code, said in ((0, None), (1, "GitHub does not give actions/runs/7: HTTP 404")):
            with self.subTest(code=code), tempfile.TemporaryDirectory() as directory:
                program = Path(directory) / "gh"
                program.write_text(f'#!/bin/sh\necho \'{{"asked": "\'"$2"\'"}}\'\necho HTTP 404 >&2\nexit {code}\n')
                program.chmod(0o755)
                with mock.patch.dict(os.environ, PATH=f"{directory}{os.pathsep}{os.environ['PATH']}"):
                    if said is None:
                        self.assertEqual(g["GhCli"]().json("actions/runs/7"),
                                         dict(asked="repos/vrai-lang/vrai/actions/runs/7"))
                    else:
                        with self.assertRaisesRegex(g["Refused"], said):
                            g["GhCli"]().json("actions/runs/7")
        with mock.patch.dict(os.environ, PATH=""), self.assertRaisesRegex(g["Refused"], "GitHub cannot be asked"):
            g["GhCli"]().json("actions/runs/7")


class Drift(Bench):
    """What the ledger repeats of the record is what the job writes."""

    def test_the_fields_are_those_of_the_job(self) -> None:
        sys.path.insert(0, str(ROOT / g["SYM"] / "origin"))
        try:
            import audit
            import verify
        finally:
            sys.path.pop(0)
        self.assertEqual(g["TYPES"], verify.FIELDS)
        self.assertEqual(audit.FORM, "form_general")

    def test_the_policy_is_computed_as_the_proposer_computes_it(self) -> None:
        self.assertEqual(self.policy, runpy.run_path(str(self.at / g["SYM"] / "auto/policy.py"))["DIGEST"])

    def test_every_file_of_the_job_judges(self) -> None:
        origin = ROOT / g["SYM"] / "origin"
        mine = {x.name for x in (*origin.glob("*.py"), *origin.glob("*.lean"))}
        judges = {Path(x).name for x in g["JUDGES"] if "/origin/" in x}
        self.assertEqual(judges, mine - {"controls.py", "test_opened.py"})

    def test_the_list_of_runs_is_read_strictly(self) -> None:
        self.assertEqual(g["listed"]("run_id\tattempt\n7\t2\n"), [g["Run"](7, 2)])
        for text in ("", "7\t1\n", "run_id\tattempt\n7\n", "run_id\tattempt\n07\t1\n", "run_id\tattempt\n7\t1\n7\t2\n"):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                g["listed"](text)


if __name__ == "__main__":
    unittest.main()
