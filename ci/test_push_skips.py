"""A push to main must not turn a failed check green by not touching its inputs.

Runs the workflows' own steps and conditions: the memo suites through their job `if`s, the
pathspec suites through `memo.py passed` (against a local stand-in for the artifacts API) and
the filter scripts.
"""

from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

from test_workflow_env import workflows

GATE = ".github/workflows/gate.yml"
STRICT = ".github/workflows/strict-acceptance.yml"
PROPS = ".github/workflows/props.yml"
FREEZE = ".github/workflows/spec-freeze.yml"

# Suites gate.yml keys in ci/memo.py, with the jobs each one decides.
MEMO_SUITES = {s: [s] for s in (
    "diffo", "discipline", "lean", "parser-roundtrip", "review", "spockir", "surface",
    "tlc-certificates", "tree-sitter", "verdicts")}
MEMO_SUITES["spock"] = ["spock", "spock-rust-tests"]
# Suites that record the commit that passed, with a file each one reads.
PASSED_SUITES = {
    "invocation-cover": "formal/Pipeline/Pipeline.lean",
    "spock-perf": "spock/crates/spock_engine/src/lib.rs",
    "spec-freeze": "formal/Pipeline/Pipeline.lean",
    "strict-acceptance": "formal/Pipeline/Pipeline.lean",
}


def expression(text, context):
    """The subset of GitHub's expression language these workflows' conditions use."""
    def token(match):
        word = match[0]
        if word.startswith("'"):
            return word
        if word == "&&":
            return " and "
        if word == "||":
            return " or "
        if word == "always()":
            return "True"
        return f"context.get({re.sub(r"\['([\w-]+)'\]", r'.\1', word)!r}, '')"

    text = text.strip().removeprefix("${{").removesuffix("}}")
    pattern = r"'[^']*'|&&|\|\||always\(\)|[a-z]+(?:\.[\w-]+|\['[\w-]+'\])+"
    source = " ".join(re.sub(pattern, token, text).split())
    return eval(source, {"__builtins__": {}}, {"context": context})


def as_output(value):
    return {True: "true", False: "false"}.get(value, value) if isinstance(value, bool) else value


def gate_jobs_run(event, changed, hit):
    """The memo-suite jobs (and spock-bins) that run when the filters and memos say this."""
    jobs = workflows()[GATE]["jobs"]
    context = {"github.event_name": event}
    for suite in MEMO_SUITES:
        context[f"steps.filter.outputs.{suite}"] = changed
        context[f"steps.memo.outputs.{suite}-hit"] = hit
    outputs = {
        f"needs.changes.outputs.{name}": as_output(expression(value, context))
        for name, value in jobs["changes"]["outputs"].items()
    }
    context.update(outputs)
    ran = set()
    for name in ["spock-bins", *(job for group in MEMO_SUITES.values() for job in group)]:
        needs = jobs[name].get("needs", [])
        needs = [needs] if isinstance(needs, str) else needs
        if "spock-bins" in needs and "spock-bins" not in ran:
            continue  # GitHub skips a job whose need was skipped
        if expression(jobs[name]["if"], context):
            ran.add(name)
    return ran


ALL_MEMO_JOBS = {job for group in MEMO_SUITES.values() for job in group} | {"spock-bins"}


class MemoSuites(unittest.TestCase):
    def test_a_push_without_a_passing_record_runs_even_when_it_touches_nothing(self):
        self.assertEqual(gate_jobs_run("push", changed="false", hit="false"), ALL_MEMO_JOBS)

    def test_a_push_whose_inputs_already_passed_skips(self):
        for changed in ("true", "false"):
            with self.subTest(changed=changed):
                self.assertEqual(gate_jobs_run("push", changed, hit="true"), set())

    def test_pull_requests_and_merge_groups_still_skip_by_path(self):
        for event in ("pull_request", "merge_group"):
            with self.subTest(event=event):
                self.assertEqual(gate_jobs_run(event, changed="false", hit="false"), set())
                self.assertEqual(gate_jobs_run(event, changed="true", hit="false"), ALL_MEMO_JOBS)
                self.assertEqual(gate_jobs_run(event, changed="true", hit="true"), set())


@contextmanager
def artifacts_api(markers):
    """Serve GET .../actions/artifacts?name= from {name: [artifact]}."""
    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            name, = parse_qs(urlsplit(self.path).query)["name"]
            body = json.dumps({"artifacts": markers.get(name, [])}).encode()
            self.send_response(200)
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_port}"
    finally:
        server.shutdown()
        thread.join()
        server.server_close()


def marker(name, sha, branch="main", head_repository=1, expired=False, created="2026-01-01T00:00:00Z"):
    return {"name": name, "expired": expired, "created_at": created,
            "workflow_run": {"head_sha": sha, "head_branch": branch,
                             "repository_id": 1, "head_repository_id": head_repository}}


def step(workflow, job, ident):
    return next(s for s in workflows()[workflow]["jobs"][job]["steps"] if s.get("id") == ident)


class Repository(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / "repo"
        (self.repo / "ci").mkdir(parents=True)
        shutil.copyfile("ci/memo.py", self.repo / "ci/memo.py")
        self.output = Path(tmp.name) / "output"
        self.git("init", "-q")
        self.commit("ci/memo.py")

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
             "-c", "commit.gpgsign=false", *args], cwd=self.repo, text=True).strip()

    def commit(self, path, content=None):
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if content is not None:
            target.write_text(content)
        self.git("add", "-f", path)
        self.git("commit", "-qm", path)
        return self.git("rev-parse", "HEAD")

    def run_step(self, script, env):
        self.output.write_text("")
        subprocess.run(["bash", "-eo", "pipefail", "-c", script], cwd=self.repo, check=True,
                       capture_output=True, text=True, timeout=30,
                       env={**os.environ, **env, "GITHUB_OUTPUT": str(self.output)})
        return dict(line.split("=", 1) for line in self.output.read_text().splitlines())

    def last_passed(self, workflow, markers, job="changes"):
        with artifacts_api(markers) as url:
            return self.run_step(step(workflow, job, "passed")["run"],
                                 {"GITHUB_API_URL": url, "GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "t"})


class PassedSuites(Repository):
    def decision(self, suite, before, head, passed_commits):
        """Whether a push of head over before runs the suite, given the commits that passed it."""
        workflow = STRICT if suite == "strict-acceptance" else GATE
        name = f"passed-{suite}"
        found = self.last_passed(workflow, {name: [
            marker(name, sha, created=f"2026-01-01T00:00:{n:02}Z") for n, sha in enumerate(passed_commits)]})
        env = {"GITHUB_EVENT_NAME": "push", "GITHUB_SHA": head, "SOURCE": head}
        if suite == "strict-acceptance":
            passed = found["passed"]
            return self.run_step(step(STRICT, "changes", "filter")["run"],
                                 {**env, "BASE": passed})["strict"]
        check = step(GATE, "changes", "freeze" if suite == "spec-freeze" else "pathspecs")
        context = {"github.event.before": before, "github.event_name": "push",
                   **{f"steps.passed.outputs.{k}": v for k, v in found.items()}}
        env.update({k: expression(v, context) for k, v in check["env"].items() if k != "SOURCE"})
        return self.run_step(check["run"], env)["changed" if suite == "spec-freeze" else suite]

    def test_only_prs_and_merge_groups_use_the_event_path_filter(self):
        condition = step(GATE, "changes", "filter").get("if", "True")
        for event in ("pull_request", "merge_group", "push"):
            self.assertEqual(expression(condition, {"github.event_name": event}), event != "push")

    def test_a_failed_check_runs_again_until_its_inputs_pass(self):
        for suite, path in PASSED_SUITES.items():
            with self.subTest(suite=suite):
                passed = self.commit(path, f"good for {suite}")
                failed = self.commit(path, f"bad for {suite}")
                later = self.commit("README.md", f"unrelated to {suite}")
                self.assertEqual(self.decision(suite, failed, later, [passed]), "true")
                self.assertEqual(self.decision(suite, failed, later, [passed, failed]), "false")

    def test_a_push_without_any_passing_record_runs(self):
        for suite in PASSED_SUITES:
            with self.subTest(suite=suite):
                # Even an unavailable previous tip must not prevent a full run.
                head = self.commit("README.md", f"unrelated to {suite}")
                self.assertEqual(self.decision(suite, "0" * 40, head, []), "true")

    def test_only_records_of_ancestors_from_main_of_this_repository_count(self):
        name = "passed-strict-acceptance"
        older = self.git("rev-parse", "HEAD")
        newer = self.commit("README.md", "newer")
        self.git("checkout", "-q", "--detach", older)
        side = self.commit("side", "not an ancestor")
        self.git("checkout", "-q", "--detach", newer)
        def found(*markers):
            return self.last_passed(STRICT, {name: list(markers)})["passed"]
        self.assertEqual(found(marker(name, older, created="2026-01-01T00:00:00Z"),
                               marker(name, newer, created="2026-01-02T00:00:00Z")), newer)
        for rejected in (marker(name, newer, branch="claude/lane"), marker(name, newer, head_repository=2),
                         marker(name, newer, expired=True), marker(name, side), marker(name, "0" * 40)):
            with self.subTest(marker=rejected):
                self.assertEqual(found(rejected), "")

    def test_a_failed_lookup_runs_the_suite(self):
        found = self.run_step(step(STRICT, "changes", "passed")["run"],
                              {"GITHUB_API_URL": "http://127.0.0.1:9", "GITHUB_REPOSITORY": "o/r",
                               "GH_TOKEN": "t"})
        self.assertEqual(found["passed"], "")


class PropertyInventory(Repository):
    def test_unrelated_push_catches_a_loss_in_the_replaced_push(self):
        for path in ("ci/elabdiff.py", "ci/props.py", "ci/refusals.py", "ci/props_expected.txt",
                     "ci/props_explanations.txt", "docs/review/items.toml",
                     "docs/review/headline-claims.md", "spock/specs/consensus.spock"):
            (self.repo / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, self.repo / path)
        self.git("add", "-f", ".")
        path = "ci/props_inventory.txt"
        inventory = Path(path).read_text()
        passed = self.commit(path, inventory + "C1 | model | invariant lost | checked | checked | -\n")
        replaced = self.commit(path, inventory)
        self.commit("README.md", "unrelated")
        steps = workflows()[PROPS]["jobs"]["inventory"]["steps"]
        check, = [s for s in steps if "props-inventory" in s.get("run", "")]
        upload = steps[-1]
        self.assertEqual(upload["if"], "github.event_name == 'push'")
        self.assertTrue(upload["with"]["overwrite"])
        name = upload["with"]["name"]
        for base in (passed, "", replaced):
            with self.subTest(base=base):
                markers = {name: [marker(name, base)]} if base else {}
                found = self.last_passed(PROPS, markers, job="inventory")
                context = {"github.event_name": "push", "github.event.before": replaced,
                           "steps.passed.outputs.passed": found["passed"]}
                result = subprocess.run(["bash", "-eo", "pipefail", "-c", check["run"]],
                                        cwd=self.repo, capture_output=True, text=True,
                                        env={**os.environ, "GITHUB_EVENT_NAME": "push",
                                             "BASE": expression(check["env"]["BASE"], context)})
                if base == replaced:
                    self.assertEqual(result.returncode, 0, result.stderr)
                else:
                    self.assertNotEqual(result.returncode, 0, "lost property was silently accepted")
                    self.assertIn("unexplained loss: C1 | model | invariant lost", result.stderr)


class SpecFreezeManifest(Repository):
    def check(self, passed, source):
        script, = [s["run"] for s in workflows()[FREEZE]["jobs"]["check"]["steps"]
                   if s.get("if") == "inputs.passed != ''"]
        return subprocess.run(["bash", "-eo", "pipefail", "-c", script], cwd=self.repo,
                              capture_output=True, env={**os.environ, "PASSED": passed, "SOURCE": source})

    def test_the_manifest_of_the_last_passing_push_cannot_be_replaced_or_removed(self):
        without = self.git("rev-parse", "HEAD")
        self.commit("formal/Cert/lake-manifest.json", '{"packages": []}')
        passed = self.commit("formal/spec-freeze.json", '{"package": "Cert"}')
        unrelated = self.commit("README.md", "unrelated")
        replaced = self.commit("formal/spec-freeze.json", "replacement")
        self.git("rm", "-q", "formal/spec-freeze.json")
        self.git("commit", "-qm", "remove")
        removed = self.git("rev-parse", "HEAD")
        self.assertEqual(self.check(passed, unrelated).returncode, 0)
        self.assertEqual(self.check(without, replaced).returncode, 0)
        for source in (replaced, removed):
            with self.subTest(source=source):
                self.assertNotEqual(self.check(passed, source).returncode, 0)

    def test_the_frozen_packages_keep_the_pins_of_the_last_passing_push(self):
        # stage() compares them with the previous push, which may be the one that failed.
        self.commit("formal/Cert/lake-manifest.json", '{"packages": [{"name": "Dep"}]}')
        for package in ("Cert", "Dep", "Other"):
            for file in ("lean-toolchain", "lakefile.toml"):
                self.commit(f"formal/{package}/{file}", "approved")
        self.commit("formal/Dep/lake-manifest.json", '{"packages": []}')
        passed = self.commit("formal/spec-freeze.json", '{"package": "Cert"}')
        other = self.commit("formal/Other/lean-toolchain", "changed")
        self.assertEqual(self.check(passed, other).returncode, 0)
        for path in ("formal/Cert/lean-toolchain", "formal/Cert/lakefile.toml",
                     "formal/Dep/lake-manifest.json", "formal/Dep/lean-toolchain"):
            with self.subTest(path=path):
                self.git("checkout", "-q", "--detach", passed)
                changed = self.commit(path, '{"packages": []} ')
                self.assertNotEqual(self.check(passed, changed).returncode, 0)


class TrustedMarkers(Repository):
    def test_a_marker_that_does_not_name_its_repository_is_not_trusted(self):
        import memo

        named = {"repository_id": 1, "head_repository_id": 1}
        runs = [None, {}, {"head_branch": "main"}, {"head_repository_id": 1},
                {"repository_id": 1}, {"repository_id": 1, "head_repository_id": 2}, named]
        artifacts = [{"name": "memo-x", "workflow_run": run} for run in runs]
        body = json.dumps({"artifacts": artifacts}).encode()
        env = {"GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "t"}
        with patch.dict(os.environ, env), patch("urllib.request.urlopen", return_value=BytesIO(body)):
            self.assertEqual([run for _, run in memo.trusted_markers("memo-x")], [named])


class Records(unittest.TestCase):
    """A failed, cancelled or skipped run records nothing."""

    def test_a_rerun_can_record_again(self):
        for path in (GATE, STRICT):
            for step in workflows()[path]["jobs"]["remember"]["steps"]:
                if "upload-artifact" in step.get("uses", ""):
                    with self.subTest(workflow=path, record=step["with"]["name"]):
                        self.assertIs(step["with"].get("overwrite"), True)

    def test_gate_records_need_a_successful_suite_job(self):
        remember = workflows()[GATE]["jobs"]["remember"]
        uploads = [s for s in remember["steps"] if "upload-artifact" in s.get("uses", "")]
        self.assertGreaterEqual(len(uploads), 16)
        for upload in uploads:
            name = upload["with"]["name"]
            suite = re.match(r"(?:memo|passed)-(.+?)(?:-\$\{\{|$)", name)[1]
            context = {"github.event_name": "push", "github.sha": "a",
                       "needs.fragment.outputs.checked": "a",
                       **{f"needs.{job}.result": "success" for job in remember["needs"]}}
            with self.subTest(upload=name):
                self.assertTrue(expression(upload["if"], context))
                for job in MEMO_SUITES.get(suite, [suite]):
                    for result in ("failure", "cancelled", "skipped"):
                        self.assertFalse(expression(upload["if"], context | {f"needs.{job}.result": result}))

    def test_strict_acceptance_records_only_a_complete_pass_on_main(self):
        job = workflows()[STRICT]["jobs"]["remember"]
        context = {"github.ref": "refs/heads/main",
                   **{f"needs.{need}.result": "success" for need in job["needs"]}}
        self.assertEqual(job["needs"], ["build", "verify", "aggregate"])
        self.assertTrue(expression(job["if"], context))
        self.assertFalse(expression(job["if"], context | {"github.ref": "refs/heads/claude/lane"}))
        for need in job["needs"]:
            for result in ("failure", "cancelled", "skipped"):
                with self.subTest(need=need, result=result):
                    self.assertFalse(expression(job["if"], context | {f"needs.{need}.result": result}))


if __name__ == "__main__":
    unittest.main()
