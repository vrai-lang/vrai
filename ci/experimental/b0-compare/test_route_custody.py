"""The route cross-check binds to the frozen inventory, not to a moving branch or a count."""
import contextlib
import io
import json
from pathlib import Path
import shutil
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
            stub = mock.Mock(return_value=dict(route="recording", detail="", seconds=0.0))
            with mock.patch.object(route_check, "corpus", return_value=Path(d)), \
                    mock.patch.object(route_check, "route", stub), \
                    contextlib.redirect_stdout(io.StringIO()):
                for shard in range(8):
                    self.assertEqual(route_check.main([d, str(Path(d) / "norepo"), str(out), str(shard), "8"]), 0)
            self.assertEqual(stub.call_count, len(INVENTORY))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(route_report.main(out, len(INVENTORY)), 0)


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
