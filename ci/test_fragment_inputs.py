"""Exercise queue reuse with committed trees and a simulated GitHub API boundary."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import fragment_inputs
from test_workflow_env import workflows


class FragmentInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lookup = (
            'if git diff --quiet --no-ext-diff --no-textconv --no-renames --ignore-submodules=none '
            '"$BASE" "$GITHUB_SHA" -- ci/fragment_inputs.py .github; then\n'
            '  git cat-file blob "$BASE:ci/fragment_inputs.py" > "$RUNNER_TEMP/fragment_inputs.py"\n'
            '  python3 -I "$RUNNER_TEMP/fragment_inputs.py" lookup\n'
            'fi\n'
        )
        cls.classifier = Path("ci/fragment_inputs.py").read_text()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(tmp.name)
        self.git("init", "-q")
        self.doc = Path("docs/F0029-example.md")
        self.code = Path("spock/src/lib.rs")
        self.skill = Path("spock/SKILL.md")
        self.write(self.doc, "design")
        self.write(self.code, 'const SKILL: &str = include_str!("../SKILL.md");')
        self.write(self.skill, "embedded")
        self.write(Path("ci/fragment_inputs.py"), self.classifier)
        self.base = self.commit()
        repo = {"full_name": "org/project"}
        self.run = dict(id=42, head_sha=self.base, head_repository=repo, repository=repo,
                        path=".github/workflows/gate.yml", event="push", head_branch="main",
                        run_attempt=1, status="completed", conclusion="success")
        self.job = dict(name="fragment / build", head_sha=self.base, run_id=42, run_attempt=1, status="completed",
                        conclusion="success", steps=[dict(name="Check complete experimental fragment",
                                                          conclusion="success")])
        env = patch.dict(os.environ, GITHUB_REPOSITORY="org/project")
        env.start()
        self.addCleanup(env.stop)
        responses = {
            f"workflows/gate.yml/runs?head_sha={self.base}&status=success&per_page=10":
                {"workflow_runs": [self.run]},
            "runs/42/jobs?per_page=100": {"jobs": [self.job]},
        }
        boundary = patch.object(fragment_inputs, "api", side_effect=responses.__getitem__)
        boundary.start()
        self.addCleanup(boundary.stop)

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
             "-c", "commit.gpgSign=false", *args], text=True).strip()

    def write(self, path, contents):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)

    def commit(self):
        self.git("add", "-f", ".")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def test_design_and_research_use_only_direct_build_evidence(self):
        self.doc.write_text("new design")
        self.write(Path("docs/research/proof-roadmap.md"), "notes")
        head = self.commit()
        for event, branch in [("push", "main"), ("merge_group", "gh-readonly-queue/main/pr-1-base")]:
            self.run.update(event=event, head_branch=branch)
            self.assertEqual(fragment_inputs.reuse(self.base, head), f"{self.base}:{head}:42")
        for obj, changes in [
            (self.run, {"event": "pull_request"}),
            (self.run, {"event": "push", "head_branch": "codex/example"}),
            (self.run, {"head_repository": {"full_name": "fork/project"}}),
            (self.run, {"path": ".github/workflows/other.yml"}),
            (self.run, {"head_sha": head}), (self.run, {"status": "in_progress"}),
            (self.run, {"conclusion": "failure"}), (self.job, {"head_sha": head}),
            (self.job, {"run_attempt": 2}), (self.job, {"conclusion": "skipped"}),
            (self.job, {"steps": []}), (self.job["steps"][0], {"conclusion": "failure"}),
        ]:
            with self.subTest(changes=changes), patch.dict(obj, changes):
                self.assertEqual(fragment_inputs.reuse(self.base, head), "")

    def test_only_plain_utf8_is_omitted(self):
        for blob in (b"here\0there", b"invalid \xff", b"version https://git-lfs.github.com/spec/v1\n"):
            with self.subTest(blob=blob):
                self.doc.write_bytes(blob)
                self.assertEqual(fragment_inputs.reuse(self.base, self.commit()), "")

    def test_committed_attributes_keep_markdown_in_the_build(self):
        for attrs in ("binary", "-text", "-diff", "filter=lfs", "diff=lfs"):
            with self.subTest(attrs=attrs):
                self.write(Path("docs/.gitattributes"), f"*.md {attrs}\n")
                tree = self.commit()
                Path("docs/.gitattributes").unlink()
                self.assertNotIn(bytes(self.doc), fragment_inputs.inputs(tree)[1])

    def workflow(self, script, head, run_id):
        proof = f"{self.base}:{head}:{run_id}"
        needs = {"changes": {"result": "success", "outputs": {
                     "spec-freeze": "false", "fragment": "true", "fragment-reuse": proof}},
                 "fragment": {"result": "skipped"}}
        env = dict(os.environ, BASE=self.base, GITHUB_SHA=head, EXPECTED=head, EVENT="merge_group",
                   NEEDS=json.dumps(needs), GITHUB_OUTPUT=str(Path("output").resolve()),
                   RUNNER_TEMP=str(Path.cwd()), GIT_NO_REPLACE_OBJECTS="1",
                   PATH=f"{Path.cwd()}{os.pathsep}{os.environ['PATH']}")
        return subprocess.run(["bash", "-eo", "pipefail", "-c", script],
                              env=env, capture_output=True, text=True)

    def test_changed_classifier_cannot_grant_itself_reuse(self):
        self.write(Path("ci/fragment_inputs.py"), 'from pathlib import Path\nPath("executed").touch()\n')
        head = self.commit()
        result = self.workflow(self.lookup, head, 1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(Path("executed").exists(), "executed the proposed classifier")
        if Path("output").exists():
            self.assertIn(Path("output").read_text().strip(), ("", "reuse="))

    def test_lookup_and_verify_check_exact_run_and_inputs(self):
        self.doc.write_text("prose")
        head = self.commit()
        # Only the GitHub API is simulated. Both lookup and verify read real Git objects.
        gh = Path("gh")
        gh.write_text(r"""#!/bin/sh
case "$2" in
  */actions/workflows/gate.yml/runs\?*) cat runs.json ;;
  */actions/runs/42) cat run.json ;;
  */actions/runs/42/jobs\?*) cat jobs.json ;;
  *) exit 1 ;;
esac
""")
        gh.chmod(0o755)
        Path("runs.json").write_text(json.dumps({"workflow_runs": [self.run]}))
        Path("run.json").write_text(json.dumps(self.run))
        Path("jobs.json").write_text(json.dumps({"jobs": [self.job]}))
        verify_script = 'python3 -I ci/fragment_inputs.py verify "$PROOF"'
        env = dict(os.environ, BASE=self.base, GITHUB_SHA=head, GITHUB_REPOSITORY="org/project",
                   GIT_NO_REPLACE_OBJECTS="1", PATH=f"{Path.cwd()}{os.pathsep}{os.environ['PATH']}")
        bad = subprocess.run(["bash", "-eo", "pipefail", "-c", verify_script],
                             env={**env, "PROOF": f"{self.base}:{head}:1"},
                             capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0, "an invented run ID passed verify")
        lookup = self.workflow(self.lookup, head, 42)
        self.assertEqual(lookup.returncode, 0, lookup.stderr)
        self.assertEqual(Path("output").read_text().strip(), f"reuse={self.base}:{head}:42")
        accepted = subprocess.run(["bash", "-eo", "pipefail", "-c", verify_script],
                                  env={**env, "PROOF": f"{self.base}:{head}:42"},
                                  capture_output=True, text=True)
        self.assertEqual(accepted.returncode, 0, accepted.stderr)
        for changed in ({"id": 1}, {"head_sha": head}, {"conclusion": "failure"}):
            with self.subTest(changed=changed):
                Path("run.json").write_text(json.dumps({**self.run, **changed}))
                res = subprocess.run(["bash", "-eo", "pipefail", "-c", verify_script],
                                     env={**env, "PROOF": f"{self.base}:{head}:42"},
                                     capture_output=True, text=True)
                self.assertNotEqual(res.returncode, 0)
        Path("run.json").write_text(json.dumps(self.run))
        Path("jobs.json").write_text(json.dumps({"jobs": [dict(self.job, conclusion="failure")]}))
        res = subprocess.run(["bash", "-eo", "pipefail", "-c", verify_script],
                             env={**env, "PROOF": f"{self.base}:{head}:42"},
                             capture_output=True, text=True)
        self.assertNotEqual(res.returncode, 0)
        Path("jobs.json").write_text(json.dumps({"jobs": [self.job]}))
        self.code.write_text("changed")
        self.git("add", str(self.code))
        semantic_head = self.commit()
        res = subprocess.run(["bash", "-eo", "pipefail", "-c", verify_script],
                             env={**env, "GITHUB_SHA": semantic_head, "PROOF": f"{self.base}:{semantic_head}:42"},
                             capture_output=True, text=True)
        self.assertNotEqual(res.returncode, 0)

    def test_mixed_group_and_changed_inputs_rebuild(self):
        for name in ["spock/SKILL.md", "spock/src/lib.rs", "formal/Pipeline/lakefile.toml",
                     "formal/Pipeline/lean-toolchain", "docs/research/whole_model.py",
                     ".github/workflows/fragment.yml", ".github/workflows/other.yml",
                     "docs/review/guide.md", "docs/research/odd\nname.md", "justfile"]:
            with self.subTest(name=name):
                self.write(Path(name), "changed")
                self.commit()
                self.doc.write_text("last PR is prose")
                self.assertEqual(fragment_inputs.reuse(self.base, self.commit()), "")
                self.git("reset", "--hard", self.base)

    def test_renames_mode_changes_and_symlinks_rebuild(self):
        self.doc.rename("docs/F0001-other.md")
        self.assertEqual(fragment_inputs.reuse(self.base, self.commit()), "")
        self.git("reset", "--hard", self.base)
        self.doc.chmod(0o755)
        self.assertEqual(fragment_inputs.reuse(self.base, self.commit()), "")
        self.doc.unlink()
        self.doc.symlink_to("../spock/SKILL.md")
        self.assertEqual(fragment_inputs.reuse(self.base, self.commit()), "")

    def test_full_build_cannot_read_omitted_prose(self):
        helper = Path("docs/research/whole_model.py")
        self.write(helper, "pass")
        self.commit()
        fragment_inputs.prepare()
        self.assertFalse(self.doc.exists())
        self.assertEqual(self.skill.read_text(), "embedded")
        self.assertTrue(helper.exists())
        self.assertEqual(self.git("diff", "--no-ext-diff", "--exit-code", "HEAD"), "")

    def test_f0_and_source_certificate_are_omitted_and_reusable(self):
        f0 = Path("formal/experimental/f0/frontend/v11/Main.lean")
        cert = Path("spock/crates/spock/src/source_certificate.rs")
        self.write(f0, "-- f0\n")
        self.write(cert, "// cert\n")
        head = self.commit()
        self.assertEqual(fragment_inputs.reuse(self.base, head), f"{self.base}:{head}:42")
        fragment_inputs.prepare()
        self.assertFalse(f0.exists())
        self.assertFalse(cert.exists())
        self.assertEqual(self.skill.read_text(), "embedded")


class CertificationJobs(unittest.TestCase):
    def test_both_independent_recipes_run_on_the_checked_head(self):
        jobs = workflows()[".github/workflows/invocation-cover.yml"]["jobs"]
        job = jobs["certified-run"]
        self.assertNotIn("strategy", job)
        self.assertNotIn("continue-on-error", job)
        step, = [s for s in job["steps"] if "just gates" in s.get("run", "")]
        self.assertIn('test "$(git rev-parse HEAD)" = "$SOURCE"', step["run"])
        self.assertIn('just gates "$RUNNER_TEMP/certified-run"', step["run"])
        self.assertEqual(jobs["scan-logs"]["needs"], ["proof", "certified-run"])
        justfile = Path("formal/experimental/certified/justfile").read_text()
        gates = justfile.split("\ngates out: (build out)\n", 1)[1].split("\n\n", 1)[0]
        self.assertIn("python3 -I -B -u controls.py", gates)
        self.assertIn("python3 -I -B -u strict_controls.py", gates)
