"""Fail-closed controls for F0026 accounting. Run via just corpus-test."""
from pathlib import Path
import unittest

from corpus import (EXTRA, FLAG_REQUIRED, ORDER, WIRE, Observation, check_contracts,
                    check_declarations, check_surface, classify, core_identities, require_exact)


class CorpusTests(unittest.TestCase):
    def test_empty_window_requires_exhaustion_in_both_modes(self):
        spec = "bench/contracts/counter.spock"
        line = "empty_window (advance, closed, successor) empty checked=256 admitted=0 witness=none"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for checker in ("lean", "rust"):
            for prefix in ("", "public-"):
                outputs[f"{checker}-{prefix}feasibility"] = Observation(1, line + "\n", "")
                outputs[f"{checker}-{prefix}provider"] = Observation(1, line + " returns=0\n", "")
        self.assertEqual(check_contracts(spec, "empty_window", 1, outputs), "rejected")
        for wrong in (Observation(1, line.replace("256", "255") + "\n", ""),
                      Observation(0, line + "\n", ""), Observation(150, "", FLAG_REQUIRED + "\n")):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check_contracts(spec, "empty_window", 1, outputs | {"lean-feasibility": wrong})

    def test_feasible_provider_must_fail_at_the_right_byte_and_promise(self):
        spec = "bench/contracts/frames.spock"
        name = "corrupt_frame (corrupt, allowed, intact)"
        feasible = Observation(0, f"{name} feasible checked=256 admitted=256 witness=0\n", "")
        bad = f"{name} postcondition failed input=255 result=0u8\n"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for checker, path in (("lean", ""), ("rust", spec + ":")):
            for prefix in ("", "public-"):
                outputs[f"{checker}-{prefix}feasibility"] = feasible
                outputs[f"{checker}-{prefix}provider"] = Observation(
                    1, bad, f"postcondition at {path}404-420\n")
        self.assertEqual(check_contracts(spec, "corrupt_frame", 1, outputs), "rejected")
        for key, wrong in (("lean-public-provider", feasible),
                           ("rust-provider", Observation(1, bad, "postcondition at 404-420\n")),
                           ("lean-provider", Observation(1, bad.replace("255", "254"),
                                                         "postcondition at 404-420\n")),
                           ("rust-public-feasibility", Observation(1, bad, ""))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_contracts(spec, "corrupt_frame", 1, outputs | {key: wrong})

    def test_both_queue_requests_are_required_in_order(self):
        spec = "bench/contracts/queue.spock"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for mode in ("feasibility", "provider"):
            status, tail = ("feasible", "") if mode == "feasibility" else ("enumerated", " returns=2")
            result = (f"queue (enqueue, space, grew) {status} checked=256 admitted=2 witness=0{tail}\n"
                      f"queue (dequeue, occupied, shrank) {status} checked=256 admitted=2 witness=1{tail}\n")
            for checker in ("lean", "rust"):
                for prefix in ("", "public-"):
                    outputs[f"{checker}-{prefix}{mode}"] = Observation(0, result, "")
        self.assertEqual(check_contracts(spec, "queue", 2, outputs), "passed")
        with self.assertRaisesRegex(ValueError, "expected 2 requests"):
            check_contracts(spec, "queue", 1, outputs)
        key = "lean-public-provider"
        first, second = outputs[key].stdout.splitlines(keepends=True)
        for wrong in (first, second + first, first + first):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check_contracts(spec, "queue", 2, outputs | {key: Observation(0, wrong, "")})

    def test_dropped_declaration_cannot_be_reported_as_no_requests(self):
        model = {"name": {"text": "m"}, "entries": []}
        graph = {"entry": "case", "files": [{"ast": {"items": [{"Model": model}]}}]}
        check_declarations(graph, ["m[Net=A]", "m[Net=B]"])
        with self.assertRaisesRegex(ValueError, "missing"):
            check_declarations(graph, [])
        model["entries"].append({"Set": {"key": {"text": "contracts"}}})
        with self.assertRaisesRegex(ValueError, "contracts"):
            check_declarations(graph, ["m"])

    def test_the_census_holds_every_addition_once(self):
        census = Path(__file__).parents[2].joinpath("ci/props_expected.txt").read_text()
        core = core_identities(census)
        require_exact("core", core, sorted(set(core)))
        rows = census.splitlines(keepends=True)
        addition = next(iter(EXTRA)) + " | model | "
        with self.assertRaisesRegex(ValueError, "additions missing"):
            core_identities("".join(row for row in rows if not row.startswith(addition)))
        other = next(row for row in rows if " | model | " in row and row.split(" | ")[0] not in EXTRA)
        keep = {f"{key} | model | " for key in EXTRA}
        short = [row for row in rows if " | model | " not in row or any(map(row.startswith, keep))]
        with self.assertRaisesRegex(ValueError, "at least"):
            core_identities("".join([*short, other]))

    def test_the_census_refuses_a_repeated_row(self):
        census = Path(__file__).parents[2].joinpath("ci/props_expected.txt").read_text()
        models = [row for row in census.splitlines(keepends=True) if row.split(" | ")[1:2] == ["model"]]
        for added in (True, False):
            row = next(row for row in models if (row.split(" | ")[0] in EXTRA) is added)
            with self.subTest(added=added), self.assertRaisesRegex(ValueError, "repeats"):
                core_identities(census + row)

    def test_only_the_second_field_makes_a_row_a_model(self):
        census = Path(__file__).parents[2].joinpath("ci/props_expected.txt").read_text()
        other = "fake.spock fake | invariant x | refused | model | tail\n"
        self.assertEqual(core_identities(census + other), core_identities(census))

    def test_identity_substitution_and_duplication(self):
        for got in (["a", "a"], ["a", "c"], ["a"], ["a", "b", "c"]):
            with self.subTest(got=got), self.assertRaises(ValueError):
                require_exact("models", ["a", "b"], got)

    def test_same_count_different_surface_gap_is_a_failure(self):
        messages = "".join(f"msg {k}: lower.rs: {r} | check: {l}\n"
                           for k, (r, l) in EXTRA.items() if r and r != l)
        d0 = messages + (f"wider {WIRE} shared_wire_order_sym: lower.rs rejects: {ORDER}\n"
              f"wider {WIRE} shared_wire_sym: lower.rs rejects: {ORDER}\n"
              "models: 347 agree (7 rejected by both, 3 with the same first message), "
              "2 accepted only by check, 0 rejected only by check (D0 failures); "
              "0 entries the parser rejected\n")
        check_surface(Observation(0, d0, ""), 349)
        combined = (d0.replace("347 agree", "355 agree").replace("7 rejected", "15 rejected")
                    .replace("3 with the same", "11 with the same"))
        check_surface(Observation(0, combined, ""), 357, 8)
        with self.assertRaises(ValueError):
            check_surface(Observation(0, combined, ""), 357, 7)
        for changed in (d0.replace("shared_wire_sym", "other"), d0.replace(ORDER, "other"),
                        d0.replace("347 agree", "346 agree"), d0.replace("leaked_fee", "other")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                check_surface(Observation(0, changed, ""), 349)

    def test_front_end_refusal_must_match_the_model_in_every_mode(self):
        rust = Observation(150, "", "model has no contracts\n")
        reason = EXTRA["examples/fee_split_rational.spock exact_split"][1]
        lean = Observation(150, "", "there's no type Rational\n")
        outputs = {"lean-off": lean}
        for mode in ("feasibility", "provider", "public-feasibility", "public-provider"):
            outputs["lean-" + mode] = lean
            outputs["rust-" + mode] = rust
        classify(0, b"ir", b"ir", outputs, surface_reason=reason)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", outputs | {"lean-provider": rust}, surface_reason=reason)

    def test_only_the_expected_refusal_is_compatible(self):
        refusal = Observation(150, "", "model has no contracts\n")
        outputs = {"lean-off": refusal}
        for checker in ("lean", "rust"):
            for mode in ("feasibility", "provider", "public-feasibility", "public-provider"):
                outputs[f"{checker}-{mode}"] = refusal
        self.assertEqual(classify(0, b"ir", b"ir", outputs), "model has no contracts")
        for wrong in (Observation(0, "", ""), Observation(150, "", "parser error"),
                      Observation(150, "admitted=0", refusal.stderr),
                      Observation(150, "", "extra\n" + refusal.stderr),
                      Observation(20, "", refusal.stderr), Observation(-9, "", "")):
            for mode in outputs:
                with self.subTest(mode=mode, wrong=wrong), self.assertRaises(ValueError):
                    classify(0, b"ir", b"ir", outputs | {mode: wrong})
        with self.assertRaises(ValueError):
            classify(1, b"ir", b"ir", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"changed", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", {})


if __name__ == "__main__":
    unittest.main()
