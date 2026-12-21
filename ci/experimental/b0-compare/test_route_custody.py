"""The route cross-check binds to the frozen inventory, not to a moving branch or a count."""
import contextlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

import frozen
import route_check
import route_report

INVENTORY, DIGEST = frozen.load()


def shard_rows() -> list[dict]:
    return [dict(snapshot=i["snapshot"], revision=i["revision"], entry=i["entry"], model=i["model"],
                 source_sha256=i["source_sha256"], static_eligible=i["eligible"],
                 static_clause=i["first_failed_clause"], route="recording", detail="", seconds=0.1)
            for i in INVENTORY]


def report(rows: list[dict]) -> int:
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        (folder / "route-0.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return route_report.main(folder, len(INVENTORY))


class Report(unittest.TestCase):
    def test_exact_frozen_set_is_accepted(self) -> None:
        self.assertEqual(report(shard_rows()), 0)

    def test_substituted_identities_with_the_right_count_are_rejected(self) -> None:
        rows = shard_rows()
        rows[0]["model"] = "substituted"
        rows[1]["entry"] = "elsewhere.spock"
        self.assertEqual(len(rows), len(INVENTORY))
        self.assertEqual(report(rows), 1)

    def test_duplicate_in_place_of_a_missing_identity_is_rejected(self) -> None:
        rows = shard_rows()
        rows[0] = dict(rows[1])
        self.assertEqual(report(rows), 1)

    def test_static_decision_or_pin_departure_is_rejected(self) -> None:
        for field, value in (("static_clause", "G9-expression"), ("source_sha256", "0" * 64),
                             ("revision", "0" * 40), ("static_eligible", True)):
            rows = shard_rows()
            rows[3][field] = value
            self.assertEqual(report(rows), 1, field)

    def test_missing_digest_is_accepted_only_for_a_load_failure(self) -> None:
        rows = shard_rows()
        rows[0]["source_sha256"] = None
        self.assertEqual(report(rows), 1)
        rows[0]["route"] = "load-failure"
        self.assertEqual(report(rows), 0)

    def test_extra_identity_is_rejected(self) -> None:
        self.assertEqual(report(shard_rows() + [dict(shard_rows()[0], model="extra")]), 1)


class Frozen(unittest.TestCase):
    def test_tampered_inventory_fails_its_pin(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            for name in (*frozen.PINNED, "SHA256SUMS"):
                shutil.copy(frozen.HERE / name, d)
            frozen.load(Path(d))
            doc = json.loads((Path(d) / "eligibility.json").read_text())
            doc["identities"][0]["model"] = "substituted"
            (Path(d) / "eligibility.json").write_text(json.dumps(doc))
            with self.assertRaises(SystemExit):
                frozen.load(Path(d))


class Producer(unittest.TestCase):
    def test_shards_cover_exactly_the_frozen_inventory_without_a_branch(self) -> None:
        """The producer must not need origin/main: it runs here against a repo path that has no git state."""
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "out"
            stub = mock.Mock(side_effect=lambda *a, pinned, **k: dict(route="recording", detail="", seconds=0.0,
                                                                      source_sha256=pinned))
            with mock.patch.object(route_check, "corpus", return_value=Path(d)), \
                    mock.patch.object(route_check, "route", stub), \
                    contextlib.redirect_stdout(io.StringIO()):
                for shard in range(8):
                    self.assertEqual(route_check.main([d, str(Path(d) / "norepo"), str(out), str(shard), "8"]), 0)
            self.assertEqual(stub.call_count, len(INVENTORY))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(route_report.main(out, len(INVENTORY)), 0)


EXPORTER = """#!/usr/bin/env python3
import json, sys
entry = sys.argv[-1]
print(json.dumps(dict(entry=entry, models=["m"], files=[dict(path=entry, module="x", ast=dict(items=[]))])))
"""
LEAN = """#!/usr/bin/env python3
open("route.out", "w").write("source")
"""


def fake_install(root: Path) -> Path:
    """An installation whose exporter and Lean are stand-ins: the route always answers source."""
    install = root / "install"
    (install / "checker").mkdir(parents=True)
    for name, text in (("surface_ast_dump", EXPORTER), ("lean", LEAN)):
        (install / name).write_text(text)
        (install / name).chmod(0o755)
    (install / "checker/tools").write_text(str(install / "lean"))
    return install


def committed_repo(root: Path, text: bytes) -> tuple[Path, str, str]:
    """A git repo holding spock/x.spock; returns the repo, its revision and the pinned graph digest."""
    repo = root / "repo"
    (repo / "spock").mkdir(parents=True)
    (repo / "spock/x.spock").write_bytes(text)
    git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
    subprocess.run([*git, "init", "-q"], cwd=repo, check=True)
    subprocess.run([*git, "add", "-A"], cwd=repo, check=True)
    subprocess.run([*git, "commit", "-qm", "x"], cwd=repo, check=True)
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    from hashlib import sha256
    digest = sha256(json.dumps([["x.spock", sha256(text).hexdigest()]], separators=(",", ":")).encode()).hexdigest()
    return repo, rev, digest


class Archive(unittest.TestCase):
    """The route must run on the pinned bytes, and its evidence must carry the digest it observed."""

    def produce(self, tamper_cache: bool = False, tamper_root: bool = False) -> list[dict] | SystemExit:
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            install = fake_install(root)
            repo, rev, digest = committed_repo(root, b"model m { }\n")
            ident = dict(snapshot="current", revision=rev, entry="x.spock", model="m", source_sha256=digest,
                         eligible=False, first_failed_clause="G2-items")
            out = root / "out"
            if tamper_cache:
                (out / "_corpus/current/spock").mkdir(parents=True)
                (out / "_corpus/current/spock/x.spock").write_bytes(b"model m { tampered }\n")
            patches = [mock.patch.object(frozen, "load", return_value=([ident], "0" * 64))]
            if tamper_root:
                fake = root / "fake"
                (fake / "spock").mkdir(parents=True)
                (fake / "spock/x.spock").write_bytes(b"model m { tampered }\n")
                patches.append(mock.patch.object(route_check, "corpus", return_value=fake))
            with contextlib.ExitStack() as stack, contextlib.redirect_stdout(io.StringIO()):
                for p in patches:
                    stack.enter_context(p)
                try:
                    route_check.main([str(install), str(repo), str(out), "0", "1"])
                except SystemExit as e:
                    return e
            self.digest = digest
            return [json.loads(l) for l in (out / "route-0.jsonl").read_text().splitlines()]

    def test_pinned_bytes_route_and_record_their_digest(self) -> None:
        rows = self.produce()
        self.assertEqual((rows[0]["route"], rows[0]["source_sha256"]), ("source", self.digest))

    def test_existing_cache_is_not_reused(self) -> None:
        got = self.produce(tamper_cache=True)
        self.assertIsInstance(got, SystemExit, got)

    def test_tampered_graph_bytes_do_not_route_and_are_recorded(self) -> None:
        rows = self.produce(tamper_root=True)
        self.assertNotEqual(rows[0]["route"], "source")
        self.assertNotEqual(rows[0]["source_sha256"], self.digest)


class Refusal(unittest.TestCase):
    def test_leaf_failure_text_survives_the_reason_cut(self) -> None:
        error = "B1/B2 verifier Some(1): B0V1Select exit 1: B0V1Select.lean:9:2: error: (deterministic) timeout at whnf, maximum number of heartbeats"
        reason, detail = route_check.refusal(error)
        self.assertEqual(reason, "B1/B2 verifier Some(1): B0V1Select")
        self.assertIn("(deterministic) timeout at whnf", detail)

    def test_plain_refusal_has_no_detail(self) -> None:
        reason, detail = route_check.refusal("unsupported: nested action continuation (Rust and IR evaluator order, #608)")
        self.assertEqual(detail, "")
        self.assertTrue(reason.startswith("unsupported"))


if __name__ == "__main__":
    unittest.main()
