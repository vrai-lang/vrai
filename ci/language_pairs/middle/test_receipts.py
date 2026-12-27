"""Mutate saved, ungraded paired diagnostics. No matrix registration."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from probe import compare, pairs


class Receipts(unittest.TestCase):
    def setUp(self):
        self.records = json.loads(Path(__file__).with_name("receipts.json").read_text())

    def check(self, model, change=None):
        case = deepcopy(self.records[model])
        name = model.rsplit("_", 1)[0]
        (key, entry), = [(k, path) for k, (path, label) in pairs().items() if name == label]
        if change is not None:
            change(case["answer"][1]["result"], case["attempts"][-1])
        compare(key, entry, name, model.endswith("_bad"), case)

    def test_local_binding(self):
        self.check("within_limit_ok")

    def test_inherited_binding(self):
        self.check("within_limit_bad")

    def test_map_trace(self):
        self.check("follows_bad")

    def test_success_uses_the_ordinary_refinement_route(self):
        self.check("follows_ok")
        with self.assertRaises(ValueError):
            self.check("follows_ok", lambda r, a: a.update(route="map"))
        with self.assertRaises(ValueError):
            self.check("follows_ok", lambda r, a: r["refinements"][0].update(spec=["other"]))

    def test_empty_callback_evidence_stays_rejected(self):
        with self.assertRaises(ValueError):
            self.check("all_small_ok")

    def test_generic_metadata_cannot_stand_in_for_a_callback(self):
        # A non-empty idle list satisfies the corpus schema but cannot identify a callback.
        with self.assertRaisesRegex(ValueError, "wrong composition"):
            self.check("all_small_ok", lambda r, a: r["generics"].update(idle=["unrelated"]))

    def test_source_claim_cannot_hide_the_binding(self):
        def remove_binding(result, attempt):
            del result["handlers"]
            result["receipt"]["statement"] = attempt["statement"] = "SourceStatementV11.Claim"

        with self.assertRaises(ValueError):
            self.check("within_limit_ok", remove_binding)

    def test_receipt_and_audit_must_match_the_requested_claim(self):
        def wrong_statement(result, attempt):
            result["receipt"]["statement"] = attempt["statement"] = "SourceStatementV11.Claim"

        for model in ("within_limit_ok", "within_limit_bad", "follows_bad"):
            with self.subTest(model=model), self.assertRaises(ValueError):
                self.check(model, wrong_statement)
            for mutation in (dict(request="0" * 64), dict(model="other"), dict(statement="other"),
                             dict(status="unverified"), dict(reason="refused"), dict(route="edge"),
                             dict(replay=0), dict(audit=True), dict(replay=True), dict(audit=0)):
                with self.subTest(model=model, mutation=mutation), self.assertRaises(ValueError):
                    self.check(model, lambda r, a: a.update(mutation))

    def test_local_claim_cannot_replace_an_inherited_one(self):
        # A well-shaped local claim with a matching audit still lacks the required origins.
        def relabel(result, attempt):
            del result["imports"]
            result["receipt"]["statement"] = attempt["statement"] = "ComposeStatementV11.Claim"

        with self.assertRaisesRegex(ValueError, "wrong composition"):
            self.check("within_limit_bad", relabel)

    def test_a_second_verdict_cannot_override_another_route(self):
        case = self.records["follows_bad"]
        case["attempts"].insert(0, dict(case["attempts"][-1], route="edge"))
        with self.assertRaises(ValueError):
            self.check("follows_bad")

    def test_map_envelope_still_binds_the_input(self):
        for field in ("command", "files", "lowered", "model", "profile", "unsigned", "experimental"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                case = deepcopy(self.records["follows_bad"])
                envelope = case["answer"][1]
                target = case if field in case else envelope
                target[field] = [None, "rejected"] if field == "lowered" else None
                compare("ModelEntry.Refines", *pairs()["ModelEntry.Refines"], True, case)

    def test_a_matched_but_different_occurrence_is_not_the_target(self):
        def move(result, attempt):
            result["refinements"][0]["position"] = 3
            result["failure"]["refinementStep"]["position"] = 3

        with self.assertRaises(ValueError):
            self.check("follows_bad", move)

    def test_map_is_only_for_the_exact_failed_request(self):
        for field, change in {
            "spec": lambda r, a: r["refinements"][0].update(spec=["other"]),
            "map": lambda r, a: r["refinements"][0].update(map=["State", "other"]),
            "open": lambda r, a: r["refinements"][0].update(open=True),
            "index": lambda r, a: r["refinements"][0].update(index=False),
            "duplicate": lambda r, a: r["refinements"].append(r["refinements"][0]),
            "engine": lambda r, a: r.update(engine="induction"),
            "length": lambda r, a: r.update(states=2.0),
            "failure position": lambda r, a: r["failure"]["refinementStep"].update(position=1),
            "failure index": lambda r, a: r["failure"]["refinementStep"].update(index=1),
            "route": lambda r, a: a.update(route="whole"),
        }.items():
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check("follows_bad", change)

    def test_binding_and_origins_must_match_the_source(self):
        for field, change in {
            "handler": lambda r, a: r["handlers"][0].update(handler="One"),
            "position": lambda r, a: r["handlers"][0].update(position=1),
            "items": lambda r, a: r["imports"]["items"].pop(),
            "order": lambda r, a: r["imports"]["origins"].reverse(),
            "position type": lambda r, a: r["imports"]["origins"][0]["entry"].update(position=False),
            "parent": lambda r, a: r["imports"]["origins"][0]["entry"].update(model="within_limit_ok"),
            "failure": lambda r, a: r["failure"]["predicateFalse"].update(slot=1),
            "route": lambda r, a: a.update(route="whole"),
        }.items():
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check("within_limit_bad", change)


if __name__ == "__main__":
    unittest.main()
