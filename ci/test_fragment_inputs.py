"""Exercise queue reuse with committed trees and a simulated GitHub API boundary."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import fragment_inputs
from test_workflow_env import workflows


class FragmentInputs(unittest.TestCase):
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
        self.base = self.commit()
        repo = {"full_name": "org/project"}
        self.run = dict(id=42, head_sha=self.base, head_repository=repo, repository=repo,
                        path=".github/workflows/gate.yml", event="push", head_branch="main",
                        run_attempt=1, status="completed", conclusion="success")
        self.job = dict(name="fragment / build", head_sha=self.base, run_id=42, run_attempt=1,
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


class CertificationJobs(unittest.TestCase):
    def test_both_independent_recipes_run_on_the_checked_head(self):
        job = workflows()[".github/workflows/invocation-cover.yml"]["jobs"]["certified-run"]
        self.assertEqual(job["strategy"], {"fail-fast": False, "matrix": {"recipe": ["gate", "strict-gate"]}})
        self.assertNotIn("continue-on-error", job)
        step, = [s for s in job["steps"] if "matrix.recipe" in s.get("run", "")]
        self.assertIn('test "$(git rev-parse HEAD)" = "$SOURCE"', step["run"])
        self.assertIn('just "${{ matrix.recipe }}"', step["run"])
