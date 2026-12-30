"""Exercise the supplemental pair and substitutions against real checked results."""
from copy import deepcopy
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from collect import BAD, ENTRY, OK, ROOT, collect, driver, encode, git, prepare, verify
from test_driver import variant


class IndexedArchive(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name) / "archive"
        self.destination = Path(tmp.name) / "checkout"
        self.source.mkdir()
        git(self.source, "init", "--quiet")
        (self.source / "input").write_bytes(b"original")
        git(self.source, "add", "input")
        tree = git(self.source, "write-tree")
        identity = "Test <test@example.invalid> 1700000000 +0000"
        raw = f"tree {tree}\nauthor {identity}\ncommitter {identity}\n\nfixture\n".encode()
        self.revision = git(self.source, "hash-object", "-t", "commit", "--stdin", data=raw)
        self.commit = raw.hex()

    def test_archive_restores_exact_head_and_leaves_original_unborn(self):
        # The original collector's unconditional rev-parse HEAD fails here.
        probe = subprocess.run(["git", "rev-parse", "HEAD"], cwd=self.source, capture_output=True)
        self.assertNotEqual(probe.returncode, 0)
        root = prepare(self.source, self.destination, self.revision, self.commit)
        self.assertEqual(git(root, "rev-parse", "HEAD"), self.revision)
        self.assertEqual((root / "input").read_bytes(), b"original")
        self.assertEqual(git(self.source, "for-each-ref"), "")
        self.assertEqual(prepare(root, self.source, self.revision, ""), root)
        with self.assertRaisesRegex(ValueError, "wrong checkout revision"):
            prepare(root, self.source, "b" * 40, self.commit)
        (root / "input").write_bytes(b"modified")
        with self.assertRaisesRegex(ValueError, "dirty checkout"):
            prepare(root, self.source, self.revision, self.commit)

    def test_archive_requires_original_tree_and_commit(self):
        with self.assertRaisesRegex(ValueError, "wrong archive revision"):
            prepare(self.source, self.destination, "b" * 40, self.commit)
        (self.source / "input").write_bytes(b"modified")
        with self.assertRaises(subprocess.CalledProcessError):
            prepare(self.source, self.destination, self.revision, self.commit)
        git(self.source, "add", "input")
        with self.assertRaisesRegex(ValueError, "wrong archive tree"):
            prepare(self.source, self.destination, self.revision, self.commit)

    def test_git_error_is_not_an_archive(self):
        (self.source / ".git/HEAD").write_text("invalid\n")
        with self.assertRaises(subprocess.CalledProcessError):
            prepare(self.source, self.destination, self.revision, self.commit)


class Pair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.checker = driver.Checker(cls.root)
        revision = os.environ.get("STATEPAIR_REVISION") or subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True).strip()
        cls.packet, cls.checked = collect(revision, cls.checker)
        cls.good = cls.packet["cases"][OK]
        cls.bad = cls.packet["cases"][BAD]

    def reject(self, changed):
        with self.assertRaises(ValueError):
            verify(encode(changed), self.packet, self.checked)

    def substitute(self, receipt):
        changed = deepcopy(self.packet)
        changed["cases"][BAD]["precondition"] = receipt
        self.reject(changed)

    def test_checked_pair(self):
        saved = os.environ.get("STATEPAIR_PACKET")
        verify(Path(saved).read_bytes() if saved else encode(self.packet), self.packet, self.checked)
        code, report = self.good["installed"]
        self.assertEqual((code, report["result"]["status"]), (0, "verified-full"))
        self.assertEqual(report["result"]["receipt"]["statement"], "SourceStatementV11.Claim")
        self.assertGreater(self.good["attempts"][-1]["audit"], 0)
        self.assertGreater(self.good["attempts"][-1]["replay"], 0)
        code, report = self.bad["installed"]
        self.assertEqual((code, report["result"]["status"]), (15, "unverified"))
        self.assertNotIn("receipt", report["result"])
        self.assertEqual(self.bad["ordinary"][1]["outcome"], dict(kind="assumption", name="positive"))
        self.assertEqual(self.checked.observed["failure"], "positive")
        receipt = self.bad["precondition"]
        self.assertEqual((receipt["index"], receipt["position"], receipt["name"]), (0, 1, "positive"))
        self.assertEqual(receipt["request"], driver.request(self.checked.observed))
        self.assertNotEqual(receipt["request"], self.good["request"])

    def test_bare_exit_and_unsupported_claims(self):
        changed = deepcopy(self.packet)
        del changed["cases"][BAD]["precondition"]
        self.reject(changed)
        for field in ("test_grade", "trace", "receipt"):
            with self.subTest(field=field):
                changed = deepcopy(self.packet)
                changed["cases"][BAD]["installed"][1]["result"][field] = self.bad["precondition"]
                self.reject(changed)
        self.substitute(self.good["installed"][1]["result"]["receipt"])

    def test_both_sides_and_provenance(self):
        other = "a" * 40 if self.packet["revision"] != "a" * 40 else "b" * 40
        for revision in (other, self.packet["revision"][:12], "0" * 40):
            self.reject(dict(self.packet, revision=revision))
        self.reject(dict(self.packet, tools={}))
        self.reject(dict(self.packet, tree="0" * 40))
        self.reject(dict(self.packet, profile=[]))
        for model in (OK, BAD):
            with self.subTest(model=model):
                self.reject(dict(self.packet, cases={model: self.packet["cases"][model]}))
                for edits in (dict(revision=other), dict(files={}), dict(attempts=[])):
                    changed = deepcopy(self.packet)
                    changed["cases"][model].update(edits)
                    self.reject(changed)
        changed = deepcopy(self.packet)
        good = changed["cases"][OK]
        good["request"] = good["installed"][1]["result"]["receipt"]["request"] = self.bad["request"]
        for attempt in good["attempts"]:
            attempt["request"] = self.bad["request"]
        self.reject(changed)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            verify(b'{"cases":{},' + encode(self.packet)[1:], self.packet, self.checked)

    def test_type_and_audit_mutations(self):
        for path, wrong in [
            ((OK, "installed", 0), False),
            ((OK, "installed", 1, "experimental"), 1),
            ((OK, "attempts", -1, "audit"), 0),
            ((OK, "attempts", -1, "replay"), True),
            ((BAD, "ordinary", 0), True),
            ((BAD, "ordinary", 1, "distinct"), False),
            ((BAD, "ordinary", 1, "outcome", "name"), "yes"),
            ((BAD, "installed", 0), 15.0),
            ((BAD, "installed", 1, "result", "status"), "refuted"),
            ((BAD, "precondition", "index"), False),
            ((BAD, "precondition", "position"), True),
            ((BAD, "precondition", "assumptions", 0, "index"), 0.0),
            ((BAD, "occurrences", 0, "position"), 1.0),
        ]:
            with self.subTest(path=path):
                changed = deepcopy(self.packet)
                obj = changed["cases"]
                for key in path[:-1]:
                    obj = obj[key]
                obj[path[-1]] = wrong
                self.reject(changed)

    def test_stateless_substitution(self):
        stateless = self.checker.run(ROOT, ENTRY, "alone_bad")
        result = stateless.raw["result"]
        self.assertEqual(result["status"], "assumptions-refuted")
        self.substitute(result["receipt"])

    def test_earlier_fault(self):
        home = self.root / "fault"
        variant(home, "fault, positive")
        fault = self.checker.run(home, "assumptions.spock", BAD)
        self.assertIsNone(fault.observed["failure"])
        self.assertIsNone(fault.receipt)
        self.assertIn("assumption 0 faults", fault.raw["result"]["reason"])
        changed = deepcopy(self.packet)
        changed["cases"][BAD]["installed"] = [fault.code, fault.raw]
        self.reject(changed)
        with self.assertRaises(ValueError):
            fault.verify(self.bad["precondition"])

    def test_repeated_name_and_import_change(self):
        before, after = self.root / "before", self.root / "after"
        for limit, home in enumerate((before, after)):
            variant(home, "yes, positive, positive", limit=limit)
        entry = "assumptions.spock"
        self.assertEqual((before / entry).read_bytes(), (after / entry).read_bytes())
        repeated = self.checker.run(before, entry, BAD)
        imported = self.checker.run(after, entry, BAD)
        first = repeated.receipt
        self.assertEqual(first["index"], 1)
        self.assertEqual(first["assumptions"][2]["name"], first["name"])
        self.assertNotEqual(imported.receipt["request"], first["request"])
        wrong = dict(first, index=2)
        with self.assertRaises(ValueError):
            repeated.verify(wrong)
        with self.assertRaises(ValueError):
            imported.verify(first)
        self.substitute(wrong)
        self.substitute(imported.receipt)

    def test_moved_parent_setting_with_refreshed_request(self):
        home = self.root / "shift"
        path = home / ENTRY
        path.parent.mkdir(parents=True)
        setting = "    assumptions = [positive];"
        path.write_text((ROOT / ENTRY).read_text().replace(setting, "    deadlock = true;\n" + setting))
        shifted = self.checker.run(home, ENTRY, BAD)
        self.assertEqual(shifted.receipt["position"], 2)
        self.assertNotEqual(shifted.receipt["request"], self.bad["request"])
        stale = dict(self.bad["precondition"], request=shifted.receipt["request"])
        with self.assertRaises(ValueError):
            shifted.verify(stale)
        self.substitute(dict(shifted.receipt, request=self.bad["request"]))


if __name__ == "__main__":
    print("optimization", sys.flags.optimize, flush=True)
    unittest.main(verbosity=2)
