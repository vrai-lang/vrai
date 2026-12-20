"""Tool-free contracts for #607. No installation or corpus execution."""

import unittest

from hosted_plan import cohorts, plan, schedule
from inventory import InventoryError


class Planning(unittest.TestCase):
    def test_frozen_populations_assigned_exactly_once(self):
        groups = cohorts()
        manifest = plan(groups, 12)
        expected = [(name, i.key) for name, group in groups.items() for i in group.inventory.identities]
        self.assertEqual(len(expected), 558)
        self.assertCountEqual([tuple(key) for shard in manifest["shards"] for key in shard], expected)
        self.assertEqual(len(manifest["shards"]), 12)
        self.assertTrue(all(manifest["shards"]))

    def test_measured_long_runs_are_split_and_excessive_plans_refused(self):
        costs = {("current", str(i)): seconds for i, seconds in enumerate([3000, 10, 2900, 80])}
        self.assertEqual([sum(costs[k] for k in s) for s in schedule(costs, 2)], [3000, 2990])
        for count in [0, 5, 65]:
            with self.assertRaises(InventoryError):
                schedule(costs, count)
        with self.assertRaisesRegex(InventoryError, "increase shard count"):
            schedule({("current", str(i)): 2400 for i in range(4)}, 1)


class Custody(unittest.TestCase):
    def test_no_local_execution(self):
        import os
        from unittest.mock import patch
        import hosted_install

        with patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(InventoryError, "GitHub-hosted Linux"):
                hosted_install.hosted()
        with patch.dict(os.environ, GITHUB_ACTIONS="true", RUNNER_ENVIRONMENT="self-hosted", RUNNER_OS="Linux"):
            with self.assertRaises(InventoryError):
                hosted_install.hosted()

    def test_verified_transit_and_independent_checker_measurement(self):
        import sys
        import tempfile
        from pathlib import Path
        from hosted_install import digest, pack, unpack, verify
        from inventory import canonical

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            root = base / "build"
            checker = root / "checker"
            checker.mkdir(parents=True)
            for name in ("spock", "surface_ast_dump"):
                (root / name).write_bytes(b"fixture")
                (root / name).chmod(0o755)
            revision = "a" * 40
            (root / "build.txt").write_text(revision)
            python = Path(sys.executable).resolve()
            lean = (base / "compiler").resolve()
            lean.write_bytes(b"fixture")
            (checker / "tools").write_text(str(lean))
            (checker / "sources.sha256").write_text("b" * 64)
            hashes = {p.name: digest(p) for p in checker.iterdir()}
            hashes.update({str(p): digest(p) for p in (lean, python)})
            manifest = checker / "manifest.json"
            manifest.write_bytes(canonical({"hashes": hashes, "python": str(python)}))
            (root / "seal").write_text(digest(manifest))
            identity = verify(root, revision, lean)
            archive = base / "transfer.tar"
            pack(root, archive)
            copy = base / "copy"
            unpack(archive, copy, digest(archive))
            self.assertEqual(verify(copy, revision, lean), identity)
            with self.assertRaisesRegex(InventoryError, "archive digest"):
                unpack(archive, base / "bad", "0" * 64)
            with self.assertRaisesRegex(InventoryError, "wrong installation revision"):
                verify(copy, "b" * 40, lean)
            (copy / "spock").write_bytes(b"other")
            self.assertNotEqual(verify(copy, revision, lean), identity)
            lean.write_bytes(b"changed")
            with self.assertRaisesRegex(InventoryError, "checker file set or digest"):
                verify(copy, revision, lean)


def example():
    from inventory import Identity
    from test_strict import ENTRY, MODEL, REQ, fixture, PINS

    setup = fixture("safe")[0]["evidence"]["identity"]["certification"]
    return (Identity(ENTRY, MODEL, (), (), REQ, (), "b" * 64),
            {"pins": PINS, "build_txt_sha256": setup["toolchain"]})


def attempt(identity, path, fixture_name="safe"):
    from test_strict import fixture
    from hosted_shard import LIMITS, commands
    from inventory import canonical, sha256

    envelope, code = fixture(fixture_name)
    data = canonical(envelope if path == "strict" else envelope["engine"]["report"])
    return {"command": commands(identity)[path], "limit_s": LIMITS[path], "exit": code,
            "timed_out": False, "wall_s": 3, "peak_bytes": 123, "stdout": data.decode(),
            "stdout_sha256": sha256(data), "stderr": "", "stderr_sha256": sha256(b"")}


class Evidence(unittest.TestCase):
    def test_safe_fixture_replays_against_both_installed_paths(self):
        from hosted_shard import replay
        from rows import Verdict

        identity, build = example()
        for path in ["strict", "rust"]:
            a = attempt(identity, path)
            self.assertEqual(replay(identity, path, a, build).verdict, Verdict.SAFE)
            for change in [dict(peak_bytes=-1), dict(wall_s=float("nan")), dict(exit=None),
                           dict(command=[]), dict(stderr="other"), dict(stdout="other")]:
                with self.assertRaises(InventoryError):
                    replay(identity, path, dict(a, **change), build)
        with self.assertRaisesRegex(InventoryError, "toolchain"):
            replay(identity, "strict", attempt(identity, "strict"), dict(build, build_txt_sha256="x"))

    def test_sanitized_streams_or_no_publication(self):
        from hosted_shard import sanitize
        from pathlib import Path

        work = Path("/home/runner/work/_temp/strict")
        self.assertEqual(sanitize(f"{work}/x /tmp/abc/a.lean", work), "$WORK/x $TMP/a.lean")
        for unsafe in ["/Users/person/x", "/home/runner/other", "password=fixture", "Bearer fixture"]:
            with self.assertRaisesRegex(InventoryError, "unsafe evidence"):
                sanitize(unsafe, work)
