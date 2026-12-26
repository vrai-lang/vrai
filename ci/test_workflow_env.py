"""Check workflow concurrency and keep credentials out of Actions logs."""

import base64
import contextlib
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import quote

import scan_cache_logs
from scan_cache_logs import findings


# Check the parsed scripts, including quoted, folded and anchored steps. Ruby's
# standard library ships with the Ubuntu runner and needs no package install.
def workflows():
    paths = sorted(Path(".github/workflows").glob("*.y*ml"))
    paths += sorted(Path(".github/actions").rglob("action.y*ml"))
    return json.loads(subprocess.check_output([
        "ruby", "-ryaml", "-rjson", "-e",
        "puts JSON.generate(ARGV.to_h { |p| [p, YAML.safe_load(File.read(p), aliases: true)] })",
        *paths,
    ]))


# Flag common dumps and tracing, without banning env as a command launcher
# or individual variable lookups. Never include the offending script in errors.
DUMP = re.compile(r"""
    (?:^|[;&|(`])\s*(?:/usr/bin/)?(?:
        printenv\b | (?:set|(?:env|export|declare|typeset)(?:[ \t]+-\w+)*)[ \t]*(?:$|[;|&>\x60)]|\#)
        | set\s+(?:-\w*x\w*|-o\s+xtrace)\b
    )
    | \btoJSON\(\s*env\s*\)
    | \bos\.environ\b(?!\s*(?:\[|\.get\b))
    | \bprocess\.env\b(?!\s*[.\[])
    | \b(?:bash|sh)\s+-\w*x\w*\b
""", re.MULTILINE | re.IGNORECASE | re.VERBOSE)


CACHE_VAR = re.compile(r"\b(?:JOG_TOKEN|NX_SELF_HOSTED_REMOTE_CACHE_ACCESS_TOKEN|"
                       r"SCCACHE_WEBDAV_TOKEN|CCACHE_REMOTE_STORAGE|TURBO_TOKEN)\b", re.I)


# Only first-attempt pushes to main share a group here. One runs and the newest waits.
# Each checks the current tree or compares with a passing ancestor, so an intervening
# push needs no run of its own. PR and merge-group checks are independent.
POST_MERGE = {
    "f0-corpus": "runs the full baseline at the pushed SHA",
    "f0-smoke": "smoke-tests the F0 tools built from its commit",
    "gate": "checks head inputs against passing memos or the last pass of each suite",
    "props": "compares with a passing inventory and reconciles all temporal requests",
    "review": "checks the entire packet and all sign-offs",
    "spock-oracles": "compares every TLC pair and runs the fixed push seeds",
    "strict-acceptance": "accepts an installation of its commit, and records only a run that passed",
    "verdicts": "runs the whole corpus at its commit; Gate's call of it keeps its own group",
}


class WorkflowEnvironment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = workflows()

    def test_supersede_only_lane_pushes_and_pull_requests(self):
        # A PR's ref is refs/pull/N/merge. Only its head identifies the lane.
        # An old rerun must never replace the current head, even while pending.
        lane = ("github.run_attempt == '1' && "
                "(github.event_name == 'push' && github.ref_type == 'branch' || "
                "github.event_name == 'pull_request') && "
                "(startsWith(github.head_ref || github.ref_name, 'codex/') || "
                "startsWith(github.head_ref || github.ref_name, 'claude/'))")
        for path, doc in self.files.items():
            events = doc.get("on", doc.get("true", {}))
            if isinstance(events, str):
                events = [events]
            if not {"push", "pull_request"}.intersection(events) and "concurrency" not in doc:
                continue
            with self.subTest(path=path):
                self.assertIn("concurrency", doc, "missing workflow concurrency group")
                # Reusable workflows inherit the caller's github.workflow. Include
                # the file stem so Gate and its callees cannot cancel each other.
                # Even with cancellation off, GitHub replaces pending runs in a
                # shared group. Give each protected run its own group, except
                # main pushes of the post-merge workflows: they filled the runners.
                stem = Path(path).stem
                shared = ""
                if stem in POST_MERGE:
                    # A reusable call has the caller's github.workflow, so Gate's stays apart.
                    called = f"github.workflow == '{stem}' && " if "workflow_call" in events else ""
                    shared = ("github.run_attempt == '1' && " + called + "github.event_name == 'push' && "
                              "github.ref == 'refs/heads/main' && 'main' || ")
                group = (stem + "-${{ github.workflow }}-${{ github.ref }}-${{ " + shared
                         + lane + " && 'first' || format('{0}-{1}', github.run_id, github.run_attempt) }}")
                self.assertEqual(doc["concurrency"], {
                    "group": group,
                    "cancel-in-progress": "${{ " + lane + " }}",
                })

    def test_dump_examples(self):
        for script in ("env", "env | sort", "true && printenv", "export -p", "set",
                       "set -euxo pipefail", "echo \"$(env)\"", "print(os.environ)",
                       "console.log(process.env)", "${{ toJSON(env) }}"):
            self.assertRegex(script, DUMP)
        for script in ("lake env lean", "env LC_ALL=C sort", "set -euo pipefail\ntrue", "set -C",
                       "os.environ['NAME']", "os.environ.get('NAME')", "process.env.NAME"):
            self.assertNotRegex(script, DUMP)

    def test_no_environment_dumps(self):
        for path, doc in self.files.items():
            jobs = doc.get("jobs", {"composite": doc.get("runs", {})})
            for job, body in jobs.items():
                for index, step in enumerate(body.get("steps", []), 1):
                    # No cache client is configured. Only the mask script may
                    # reference the cache variables, never interpolate a secret.
                    checked = dict(step)
                    if index == 1 and step.get("name") == "Mask runner cache credentials":
                        checked.pop("env")
                        if "secrets." not in step["run"]:
                            checked.pop("run")
                    if CACHE_VAR.search(json.dumps(checked)):
                        self.fail(f"{path}: {job} step {index} exposes a cache variable")
                    for field in ("run", "shell"):
                        if DUMP.search(step.get(field, "")):
                            self.fail(f"{path}: {job} step {index} dumps the environment or traces commands")
                    if re.search(r"\btoJSON\(\s*env\s*\)", json.dumps(step), re.I):
                        self.fail(f"{path}: {job} step {index} serializes the environment")

    def test_mask_first(self):
        scripts = set()
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                runner = str(body.get("runs-on", ""))
                if "jog" not in runner.lower() and "CI_RUNNER" not in runner:
                    continue  # Hosted-only jobs and calls to reusable workflows.
                first = body["steps"][0]
                if "if" in first or "::add-mask::" not in first.get("run", ""):
                    self.fail(f"{path}: {job} must mask runner credentials before other steps")
                self.assertEqual(first["shell"], "bash")
                self.assertEqual(first["env"], {"JOG_TOKEN": "${{ secrets.JOG_TOKEN }}"})
                if "working-directory" in body.get("defaults", {}).get("run", {}):
                    self.assertEqual(first.get("working-directory"), ".")
                scripts.add(first["run"])
        self.assertEqual(len(scripts), 1, "use the same mask script across workflows")
        script, = scripts
        values = {"NX_SELF_HOSTED_REMOTE_CACHE_ACCESS_TOKEN": "fake-nx",
                  "TURBO_TOKEN": "fake-turbo", "SCCACHE_WEBDAV_TOKEN": "fake-sccache",
                  "CCACHE_REMOTE_STORAGE": "https://example.invalid/|bearer-token=fake-ccache"}
        for env, expected in (({}, set()), (values, {*values.values(), "fake-ccache"}),
                              ({"TURBO_TOKEN": "a%0A\r\nb"}, {"a%250A%0D%0Ab"})):
            result = subprocess.run(["bash", "-eo", "pipefail", "-c", script], env=env,
                                    text=True, capture_output=True, check=True)
            self.assertEqual(result.stderr, "")
            self.assertCountEqual(result.stdout.splitlines(), ["::add-mask::" + v for v in expected])

        token = "synthetic+/= %"
        result = subprocess.run(["bash", "-eo", "pipefail", "-c", script],
                                env={**values, "JOG_TOKEN": token}, text=True, capture_output=True, check=True)
        expected = [*values.values(), "fake-ccache", token, "Bearer " + token,
                    "Authorization: Bearer " + token, base64.b64encode(token.encode()).decode(),
                    quote(token, safe=""), "https://example.invalid/|bearer-token=" + token]
        self.assertEqual(result.stderr, "")
        self.assertCountEqual(result.stdout.splitlines(), ["::add-mask::" + v.replace("%", "%25") for v in expected])

    def test_scan_includes_headers_and_unlabelled_tokens(self):
        token = b"jog_" + b"x" * 32
        lines = [b"Current runner: jog-12345678-123456789abc", b"  JOG_TOKEN: ***",
                 b"  SCCACHE_WEBDAV_TOKEN: " + token, b"  CCACHE_REMOTE_STORAGE: https://host|bearer-token=***",
                 b"https://cache/" + token, base64.b64encode(token), b"  TURBO_TOKEN: unexpected",
                 b"c=$" + b"{JOG_TOKEN:i:1}"]
        self.assertEqual(list(findings(lines)), [(3, "SCCACHE_WEBDAV_TOKEN"), (5, "JOG_TOKEN"),
                                                (6, "JOG_TOKEN"), (7, "TURBO_TOKEN")])

    def scan_against(self, failures: dict[str, int]) -> tuple[int, int]:
        """Run the scan with a `gh` that fails each request the given number of times first;
        returns the exit code and the seconds the scan would have waited."""
        with tempfile.TemporaryDirectory() as tmp:
            gh = Path(tmp, "gh")
            gh.write_text(f"""#!/bin/bash
case "$*" in *logs*) kind=log ;; *) kind=list ;; esac
echo >> "{tmp}/$kind"
limit=$([ $kind = log ] && echo {failures.get("log", 0)} || echo {failures.get("list", 0)})
if (( $(wc -l < "{tmp}/$kind") <= limit )); then echo 'HTTP 503' >&2; exit 1; fi
if [ $kind = list ]; then echo 7; else echo 'a clean line'; fi
""")
            gh.chmod(0o755)
            waited = []
            env = {"PATH": f"{tmp}:{os.environ['PATH']}", "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1"}
            with patch.dict(os.environ, env), patch("scan_cache_logs.time.sleep", waited.append), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                code = scan_cache_logs.main()
            return code, sum(waited)

    def test_scan_rides_out_a_github_outage_of_over_a_minute(self):
        for request in ("list", "log"):
            with self.subTest(request=request):
                code, waited = self.scan_against({request: 6})
                self.assertEqual(code, 0)
                self.assertGreaterEqual(waited, 60)

    def test_scan_still_fails_when_github_never_answers(self):
        for request in ("list", "log"):
            with self.subTest(request=request):
                code, waited = self.scan_against({request: 1000})
                self.assertEqual(code, 1)
                self.assertTrue(100 <= waited <= 180, waited)

    def test_every_elan_installer_is_the_reviewed_script(self):
        # The shared installer runs a copy kept beside it, so an outage of
        # raw.githubusercontent.com does not stop it. spec-freeze checks out a head that may
        # predate the copy, so it still downloads the script.
        action = Path(".github/actions/lean")
        installer = (action / "install-elan.sh").read_text()
        check = re.search(r'echo "([0-9a-f]{64})  \$script" \| shasum -a 256 -c -\n' +
                          r'sh "\$script" ', installer)
        self.assertIsNotNone(check, "the copy runs without its digest check")
        self.assertNotIn("curl ", installer)
        self.assertEqual(sha256((action / "elan-init.sh").read_bytes()).hexdigest(), check[1])
        downloads = {}
        for path, doc in self.files.items():
            jobs = doc.get("jobs", {}).values() if "jobs" in doc else [doc["runs"]]
            for job in jobs:
                run = "\n".join(step.get("run", "") for step in job.get("steps", []))
                if "elan-init.sh" in run:
                    downloads[path] = run
        self.assertEqual(list(downloads), [".github/workflows/spec-freeze.yml"])
        text = downloads[".github/workflows/spec-freeze.yml"]
        line, = [line for line in text.splitlines() if "curl " in line and "elan-init.sh" in line]
        # curl doubles the pause from one second, so seven retries wait 127 seconds.
        self.assertIn("curl -fsSL --retry 7 --retry-all-errors ", line)
        self.assertNotIn("--retry-delay", line)
        # A fixed commit, and the same digest as the copy, checked before the script runs.
        url = re.search(r"leanprover/elan/[0-9a-f]{40}/elan-init\.sh -o (\S+)", line)
        self.assertIsNotNone(url, "the download is not pinned to a commit")
        target = url[1].strip('"')
        self.assertRegex(text, r'echo "' + check[1] + '  ' + re.escape(target) +
                         r'" \| shasum -a 256 -c -\n\s*sh "' + re.escape(target) + '"')

    def test_callers_allow_nested_log_scan(self):
        # GitHub validates permissions even for a scan skipped in workflow_call.
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                target = body.get("uses", "").removeprefix("./")
                if "scan-logs" in self.files.get(target, {}).get("jobs", {}):
                    permissions = body.get("permissions", doc.get("permissions", {}))
                    self.assertEqual(permissions.get("actions"), "read", f"{path}: {job}")

    def test_final_scan_waits_for_every_job(self):
        for path, doc in self.files.items():
            events = doc.get("on", doc.get("true", {}))
            if "jobs" not in doc or set(events) == {"workflow_call"}:
                continue
            jobs = doc["jobs"]
            scan = jobs["scan-logs"]
            self.assertEqual(set(scan["needs"]), set(jobs) - {"scan-logs"}, path)
            self.assertEqual(scan["uses"], "./.github/workflows/cache-log-scan.yml")
            self.assertNotIn("secrets", scan)
