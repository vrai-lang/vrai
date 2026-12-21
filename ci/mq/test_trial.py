"""Exercise the experiment with real ZIP members and synthetic API records. No toolchains."""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from compare import compare, decisions, SNAPSHOTS
from restore import authorize, BRANCH, REPO, restore
from seed import sha

PIN = dict(run=7, sha="a" * 40, attempt=1, artifact=9, digest="b" * 64)


class Producer(unittest.TestCase):
    def test_only_the_exact_successful_experimental_job_and_artifact_qualify(self) -> None:
        repo = dict(full_name=REPO)
        run = dict(id=7, head_sha=PIN["sha"], run_attempt=1, head_branch=BRANCH, repository=repo,
                   head_repository=repo, path=".github/workflows/mq-seed.yml", event="push",
                   status="completed", conclusion="success")
        jobs = [dict(name="seed", run_id=7, run_attempt=1, head_sha=PIN["sha"], conclusion="success")]
        artifact = dict(id=9, expired=False, name="experimental-objects-1", workflow_run=run,
                        digest="sha256:" + PIN["digest"])
        authorize(PIN, run, jobs, artifact)
        for field, value in dict(head_branch="main", event="pull_request", head_repository={"full_name": "fork"},
                                 id=1, run_attempt=2, path="other", head_sha="f"*40, conclusion="failure").items():
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unauthorized producer"):
                authorize(PIN, dict(run, **{field: value}), jobs, artifact)
        with self.assertRaisesRegex(ValueError, "missing producer job"):
            authorize(PIN, run, [], artifact)
        for field, value in dict(id=4, expired=True, digest="other", workflow_run=dict(run, id=1)).items():
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "foreign or expired"):
                authorize(PIN, run, jobs, dict(artifact, **{field: value}))


class Objects(unittest.TestCase):
    def setUp(self) -> None:
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.zip = self.root / "objects.zip"
        self.edges = {f"Test.Module{i}": [] for i in range(297)}
        self.inputs = {"runtime": {"sysroot": "x"}, "sources": "y"}
        self.pin = PIN.copy()

    def bundle(self, stale: bool = False, extra: bool = False) -> None:
        hashes = {}
        with ZipFile(self.zip, "w") as archive:
            for module in self.edges:
                name = module.replace(".", "/") + ".olean"
                hashes[name] = hashlib.sha256(module.encode()).hexdigest()
                archive.writestr("modules/" + name, b"stale" if stale and module == "Test.Module2" else module.encode())
            if extra:
                archive.writestr("unexpected.olean", b"")
            producer = dict(GITHUB_REF="refs/heads/" + BRANCH, GITHUB_REPOSITORY=REPO,
                            GITHUB_RUN_ID="7", GITHUB_RUN_ATTEMPT="1", GITHUB_SHA=PIN["sha"])
            archive.writestr("manifest.json", json.dumps(dict(producer=producer, inputs=self.inputs, objects=hashes)))
        self.pin["digest"] = sha(self.zip)

    def test_only_requested_objects_restore(self) -> None:
        self.bundle()
        out = self.root / "modules"
        restore(self.zip, self.pin, self.inputs, self.edges, out)
        self.assertEqual(len(list(out.rglob("*.olean"))), 297)
        self.assertEqual((out / "Test/Module0.olean").read_bytes(), b"Test.Module0")

    def test_stale_object_rejected_even_with_matching_archive_digest(self) -> None:
        self.bundle(stale=True)
        with self.assertRaisesRegex(ValueError, "stale object"):
            restore(self.zip, self.pin, self.inputs, self.edges, self.root / "modules")

    def test_unexpected_archive_entry_rejected_before_extraction(self) -> None:
        self.bundle(extra=True)
        with self.assertRaisesRegex(ValueError, "inventory"):
            restore(self.zip, self.pin, self.inputs, self.edges, self.root / "modules")
        self.assertFalse((self.root / "modules").exists())

    def test_changed_toolchain_source_or_archive_cannot_restore(self) -> None:
        self.bundle()
        for update in (dict(runtime=dict(sysroot="z")), dict(sources="z")):
            with self.assertRaisesRegex(ValueError, "changed checker inputs"):
                restore(self.zip, self.pin, dict(self.inputs, **update), self.edges, self.root / "modules")
        self.zip.write_bytes(b"corrupt")
        with self.assertRaisesRegex(ValueError, "archive digest"):
            restore(self.zip, self.pin, self.inputs, self.edges, self.root / "modules")


class Equality(unittest.TestCase):
    def setUp(self) -> None:
        result = dict(outcome="verified", verdict="safe", failing=None, requests={"r": "verified"},
                      exit=0, timed_out=False, wall_s=10)
        rows = {name: decisions({str(i): dict(source_sha256=str(i), strict=result.copy(), rust=result.copy())
                                 for i in range(count)}) for name, (_, count) in SNAPSHOTS.items()}
        self.context = dict(revision="a"*40, run="10", attempt="1")
        self.cold = dict(arm="cold", session=self.context, plan={}, objects={str(i): str(i) for i in range(297)},
                         pins=dict(checker="1"*64), snapshots=rows)
        self.warm = deepcopy(dict(self.cold, arm="warm"))

    def test_different_revisions_or_objects_or_seals_fail(self) -> None:
        compare(self.cold, self.warm, self.context)
        for field, key in (("session", "revision"), ("objects", "2"), ("pins", "checker")):
            other = deepcopy(self.warm)
            other[field][key] = "different"
            with self.subTest(field=field), self.assertRaises(ValueError):
                compare(self.cold, other, self.context)

    def test_missing_identity_fails(self) -> None:
        self.warm["snapshots"]["pinned"].pop("2")
        with self.assertRaisesRegex(ValueError, "incomplete pinned"):
            compare(self.cold, self.warm, self.context)

    def test_one_verdict_or_request_difference_fails(self) -> None:
        for cohort, path, field in (("current", "strict", "verdict"), ("pinned", "rust", "outcome"),
                                    ("current", "strict", "requests")):
            other = deepcopy(self.warm)
            other["snapshots"][cohort]["2"][path][field] = "different"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "decision differences"):
                compare(self.cold, other, self.context)
