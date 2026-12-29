"""Mutate saved, ungraded paired diagnostics. No matrix registration."""
from copy import deepcopy
import json
import os
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from probe import compare, main, pairs
from run import digest
from test_seq_composed import DIRECT, compose, example
from validate import CORPUS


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

    def test_ordinary_trace_matches_the_source_pair(self):
        for key, wrong_action in (("ModelEntry.Type", "State::jump"),
                                  ("ModelEntry.Refines", "State::stop"),
                                  ("expect.deadlock", "State::jump"),
                                  ("BinaryOp.Add", "State::toggle"),
                                  ("method.seq.fold", "State::toggle"),
                                  *((key, "State::toggle") for key in DIRECT)):
            entry, name = pairs()[key]
            # Only the broken fold sibling has a saved receipt.
            siblings = (True,) if key == "method.seq.fold" else (False, True)
            for broken in siblings:
                model = name + ("_bad" if broken else "_ok")
                original = example(key, broken) if key in DIRECT else self.records[model]
                if key != "method.seq.fold" or "specialization" in CORPUS:
                    compare(key, entry, name, broken, original)
                changes = {"loop": lambda stock: stock.update(back_to=0)}
                if broken:
                    changes.update({
                        "initial action": lambda s: s["trace"][0].update(action=wrong_action),
                        "action": lambda s: s["trace"][1].update(action=wrong_action),
                        "initial args": lambda s: s["trace"][0]["args"].append(0),
                        "args": lambda s: s["trace"][1]["args"].append(0),
                        "extra field": lambda s: s["trace"][1]["state"].update(extra=2),
                    })
                else:
                    changes["empty object"] = lambda s: s.update(trace={})
                for field, change in changes.items():
                    with self.subTest(model=model, field=field):
                        case = deepcopy(original)
                        change(case["stock"][1])
                        with self.assertRaisesRegex(ValueError, "wrong ordinary trace"):
                            compare(key, entry, name, broken, case)

    def test_atoms_inherits_size_instead_of_jump(self):
        key = "ModelEntry.Atoms"
        entry, name = pairs()[key]
        model = name + "_bad"
        # Rebind a two-state invariant example to the cardinality fixture.
        case = deepcopy(self.records["successor_bad"])
        case["command"][2] = entry
        case["command"][4] = case["answer"][1]["model"] = case["attempts"][0]["model"] = model
        case["files"] = {entry: digest(entry)}
        stock = case["stock"][1]
        stock["outcome"]["name"] = f"State::{name}"
        stock["trace"][1]["action"] = "State::size"
        compare(key, entry, name, True, case)
        stock["trace"][1]["action"] = "State::jump"
        with self.assertRaisesRegex(ValueError, "wrong ordinary trace"):
            compare(key, entry, name, True, case)

    def test_inherited_limit_is_two_in_both_states(self):
        key = "ModelEntry.Type"
        for index in (0, 1):
            for limit in ({"n": 1}, {"n": 2.0}, {}, None):
                with self.subTest(index=index, limit=limit):
                    case = deepcopy(self.records["within_limit_bad"])
                    state = case["stock"][1]["trace"][index]["state"]
                    if limit is None:
                        del state["limit"]
                    else:
                        state["limit"] = limit
                    with self.assertRaisesRegex(ValueError, "wrong ordinary trace"):
                        compare(key, *pairs()[key], True, case)

    def replay(self, *ids):
        # Exercise cold setup without needing Lean for saved receipts.
        checker = Mock(DISCOVERY=CORPUS["check"].DISCOVERY)
        linked = set()
        checker.writer.side_effect = lambda lean, lib, name: linked.add(name)

        def collect(entry, model, log):
            self.assertEqual(linked, set(checker.DISCOVERY))
            return self.records[model]

        with patch.dict(os.environ), patch.dict(CORPUS, check=checker), patch("probe.collect", collect):
            main(list(ids))

    def test_same_request_retries_pass_on_each_run(self):
        for _ in range(2):
            self.replay("ModelEntry.Type", "expect.deadlock")

    def test_reused_request_with_matching_attempts(self):
        case = self.records["within_limit_ok"]
        for source in ("within_limit_bad", "follows_ok"):
            with self.subTest(source=source):
                request = self.records[source]["answer"][1]["result"]["receipt"]["request"]
                case["answer"][1]["result"]["receipt"]["request"] = request
                for attempt in case["attempts"]:
                    attempt["request"] = request
                self.check("within_limit_ok")
                if source == "follows_ok":
                    self.replay("ModelEntry.Refines")
                    self.replay("ModelEntry.Type")
                with self.assertRaisesRegex(SystemExit, "reused request"):
                    self.replay("ModelEntry.Type", "ModelEntry.Refines")

    def test_map_trace(self):
        self.check("follows_bad")

    def test_success_uses_the_ordinary_refinement_route(self):
        self.check("follows_ok")
        with self.assertRaises(ValueError):
            self.check("follows_ok", lambda r, a: a.update(route="map"))
        with self.assertRaises(ValueError):
            self.check("follows_ok", lambda r, a: r["refinements"][0].update(spec=["other"]))

    def test_deadlock_explains_the_exact_omission(self):
        for model in ("live_ok", "live_bad"):
            self.check(model)
            for field, change in {
                "missing": lambda r, a: r.pop("omissions"),
                "expectation": lambda r, a: r["omissions"][0].update(reason={"test-expectation": "ok"}),
                "position": lambda r, a: r["omissions"][0].update(setting=["expect", 2]),
                "route": lambda r, a: a.update(route="edge"),
                "reason": lambda r, a: a.update(reason="unrelated"),
            }.items():
                with self.subTest(model=model, field=field), self.assertRaises(ValueError):
                    self.check(model, change)

    def test_deadlock_rejects_consistent_claims_about_other_parts(self):
        def step(result, attempt):
            result["receipt"]["statement"] = attempt["statement"] = "StepStatementV11.Claim"
            result["step_properties"] = dict(position=0, names=[])

        def compose(result, attempt):
            result["receipt"]["statement"] = attempt["statement"] = "ComposeStatementV11.Claim"
            result["handlers"] = [dict(effect="Fake", handler="Fake", position=0)]

        for model, change in (("live_ok", step), ("live_bad", compose)):
            with self.subTest(model=model), self.assertRaises(ValueError):
                self.check(model, change)
            # The original probe also accepted the forged claim without an explanation.
            del self.records[model]["answer"][1]["result"]["omissions"]
            with self.subTest(model=model, missing=True), self.assertRaises(ValueError):
                self.check(model, change)

    def test_only_the_matching_proposal_may_precede_the_projection(self):
        case = self.records["live_ok"]
        proposal, final = case["attempts"]
        for change in (dict(reason="-"), dict(statement="other"), dict(route="whole"),
                       dict(status="refuted"), dict(audit=False)):
            case["attempts"] = [dict(proposal, **change), final]
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check("live_ok")

    def test_finite_proofs_reject_trace_and_symmetry_routes(self):
        for model in ("follows_ok", "successor_ok"):
            result = self.records[model]["answer"][1]["result"]
            result["engine"] = "finite"
            del result["receipt"]["invariants"]
            for route in ("whole", "slots"):
                self.check(model, lambda r, a: a.update(route=route))
            for route in ("edge", "spans", "spansC", "orbit", "map"):
                with self.subTest(model=model, route=route), self.assertRaises(ValueError):
                    self.check(model, lambda r, a: a.update(route=route))

    def test_induction_route_agrees_with_receipt(self):
        self.check("follows_ok")
        with self.assertRaises(ValueError):
            self.check("follows_ok", lambda r, a: a.update(route="symbolic"))
        self.records["follows_ok"]["answer"][1]["result"]["receipt"]["invariants"] = "declared"
        self.check("follows_ok", lambda r, a: a.update(route="symbolic"))
        with self.assertRaises(ValueError):
            self.check("follows_ok")

    def test_a_success_has_no_failure_even_if_null(self):
        for model in ("follows_ok", "live_ok", "successor_ok"):
            with self.subTest(model=model), self.assertRaises(ValueError):
                self.check(model, lambda r, a: r.update(failure=None))

    def test_no_trailing_contradictory_verdict(self):
        for model in ("follows_ok", "successor_ok", "live_ok"):
            attempts = self.records[model]["attempts"]
            attempts.append(dict(attempts[-1], status="refuted", route="map"))
            with self.subTest(model=model), self.assertRaises(ValueError):
                self.check(model)

    def test_only_the_requested_invariant_trace_is_accepted(self):
        self.check("successor_bad")
        with self.assertRaises(ValueError):
            self.check("successor_bad", lambda r, a: a.update(route="edge"))
        with self.assertRaises(ValueError):
            self.check("successor_bad", lambda r, a: r["failure"]["predicateFalse"].update(slot=False))

    def test_ordinary_exit_and_state_are_integers(self):
        stock = self.records["successor_bad"]["stock"]
        stock[0] = True
        with self.assertRaises(ValueError):
            self.check("successor_bad")
        stock[0] = 1
        stock[1]["trace"][0]["state"]["n"] = False
        with self.assertRaises(ValueError):
            self.check("successor_bad")

    def test_nested_try_uses_the_invariant_verdict(self):
        self.check("added_bad")
        with self.assertRaises(ValueError):
            self.check("added_ok")

    def test_direct_sequence_invariants(self):
        for key in DIRECT:
            for broken in (False, True):
                with self.subTest(key=key, broken=broken):
                    case = example(key, broken)
                    self.assertEqual(case["answer"][1]["result"]["receipt"]["statement"], "SourceStatementV11.Claim")
                    self.assertEqual(case["attempts"][-1]["route"], "spans" if broken else "proposed")
                    compare(key, *pairs()[key], broken, case)

    def test_direct_sequence_rejects_callback_evidence_and_wrong_requests(self):
        for key in DIRECT:
            entry, name = pairs()[key]
            for broken in (False, True):
                with self.subTest(key=key, broken=broken):
                    case = example(key, broken)
                    case["attempts"][-1]["request"] = "0" * 64
                    with self.assertRaisesRegex(ValueError, "attempt for another request"):
                        compare(key, entry, name, broken, case)

                    case = example(key, broken)
                    names = ["Fn?0", "apply?0"]
                    case["answer"][1]["result"]["generics"] = dict(copies=[], idle=[], generated=names)
                    with self.assertRaisesRegex(ValueError, "a part that it cannot have"):
                        compare(key, entry, name, broken, case)
                    compose(case, broken, names)
                    with self.assertRaisesRegex(ValueError, "another statement"):
                        compare(key, entry, name, broken, case)

    def test_archived_sequence_compositions_are_stale(self):
        with self.assertRaisesRegex(ValueError, "a part that says nothing"):
            self.check("all_small_ok")
        with self.assertRaisesRegex(ValueError, "another statement"):
            self.check("any_small_ok")
        # Even a nonempty, well-shaped part cannot justify a composed claim.
        with self.assertRaisesRegex(ValueError, "another statement"):
            self.check("all_small_ok", lambda r, a: r["generics"].update(idle=["unrelated"]))

    def test_fold_requires_the_fold_helper(self):
        if "specialization" in CORPUS:
            self.check("decimal_digits_bad")
        else:
            # The older corpus schema must still refuse generated declarations.
            with self.assertRaisesRegex(ValueError, "a part that says nothing"):
                self.check("decimal_digits_bad")
        with self.assertRaisesRegex(ValueError, "wrong composition"):
            self.check("decimal_digits_bad", lambda r, a: r["generics"].update(generated=["Fn?0", "apply?0"]))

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
