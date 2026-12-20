#!/usr/bin/env python3
"""Tool-free tests of the F0029 differential: generator, comparison, plants and minimizer."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import backends  # noqa: E402
import compare  # noqa: E402
import directed  # noqa: E402
import shrink  # noqa: E402
import witness  # noqa: E402

ATOMS = {"p1": ("a", 0), "p2": ("a", 1), "Fresh": ("v", 0), "Used": ("v", 1), "Done": ("v", 2)}


def o(backend: str, status: str, **rest) -> dict:
    return backends.outcome(backend, status, **rest)


class Generator(unittest.TestCase):
    def test_seeded_and_stable(self):
        for seed in (1, 7, 99):
            a, b = directed.generate(seed), directed.generate(seed)
            self.assertEqual(a.source, b.source)
            self.assertEqual(a.tags, b.tags)
        self.assertNotEqual(directed.generate(1).source, directed.generate(2).source)

    def test_targets_the_fragment(self):
        tags = set().union(*(directed.generate(s).tags for s in range(1, 201)))
        for wanted in ("actor_choice", "bound_multi_arm", "helper_action", "generic_helper",
                       "nat_arith", "int_overflow", "range_binder", "map_atom_key", "map_range_key",
                       "set_field", "initial_choice", "constraint", "deadlock_false", "enum_field",
                       "int_to_nat", "atom_start", "second_model", "inductive"):
            self.assertIn(wanted, tags)

    def test_one_model_and_balanced_braces(self):
        for seed in range(1, 101):
            p = directed.generate(seed)
            self.assertEqual(p.source.count("model m {"), 1)
            self.assertEqual(len(p.models), p.source.count("model "))
            self.assertEqual(p.source.count("{"), p.source.count("}"), seed)


class Cells(unittest.TestCase):
    def test_agreement_and_each_disagreement(self):
        trace = [{"x": 0}, {"x": 1}]
        f_trace = [{"number": {"i": 0}}, {"number": {"i": 1}}]
        rust = o("rust", "violation", property="S::p", trace=trace)
        same = o("f0029", "violation", property="S::p", trace=f_trace)
        self.assertEqual(compare.cell(rust, same, ATOMS), {"class": "agree", "notes": ["trace values equal"]})
        cases = {
            "disagree:verdict": o("f0029", "safe", distinct=2),
            "disagree:failure": o("f0029", "fault", trace=f_trace),
            "disagree:property": o("f0029", "violation", property="S::q", trace=f_trace),
            "disagree:trace_length": o("f0029", "violation", property="S::p", trace=f_trace[:1]),
            "refused": o("f0029", "unsupported", detail="x"),
            "accepts_rejected": o("f0029", "rejected", detail="x"),
            "protocol": o("f0029", "evidence_failure", detail="x"),
        }
        for want, other in cases.items():
            self.assertEqual(compare.cell(rust, other, ATOMS)["class"], want)

    def test_different_shortest_path_is_a_note(self):
        rust = o("rust", "violation", property="S::p", trace=[{"x": 0}, {"x": 2}])
        f = o("f0029", "violation", property="S::p", trace=[{"number": {"i": 0}}, {"number": {"i": 1}}])
        self.assertEqual(compare.cell(rust, f, ATOMS), {"class": "agree", "notes": ["trace values differ at equal length"]})

    def test_atoms_maps_and_records_canonicalize(self):
        rust = {"fill": [["p1", 0], ["p2", 1]], "flag": True}
        f = {"pair": {"left": {"map": {"entries": [[{"atom": {"id": 0}}, {"number": {"i": 0}}],
                                                    [{"atom": {"id": 1}}, {"number": {"i": 1}}]]}},
                      "right": {"flag": {"b": True}}}}
        self.assertEqual(backends.canonical_rust(rust, ATOMS), backends.canonical_f0029(f))

    def test_variants_sets_and_sequences_canonicalize(self):
        unit = {"flag": {"b": False}}
        rust = {"mode": "Done", "seen": ["p2"], "log": [], "first": "Fresh", "mid": "Used"}
        f = {"pair": {"left": {"inr": {"v": {"inr": {"v": unit}}}},
                      "right": {"pair": {"left": {"set": {"items": [{"atom": {"id": 1}}]}},
                                         "right": {"pair": {"left": {"seq": {"items": []}},
                                                            "right": {"pair": {"left": {"inl": {"v": unit}},
                                                                               "right": {"inr": {"v": {"inl": {"v": unit}}}}}}}}}}}}
        self.assertEqual(backends.canonical_rust(rust, ATOMS), backends.canonical_f0029(f))
        with self.assertRaises(backends.Opaque):
            backends.canonical_f0029({"inl": {"v": {"number": {"i": 3}}}})

    @staticmethod
    def graph(**lists: list[str]) -> dict:
        """The exporter's shape for `model m { KEY = [Owner::member, ..]; .. }`."""
        def ref(name: str) -> dict:
            return {"kind": {"Path": {"segments": [{"text": t} for t in name.split("::")]}}}
        entries = [{"Set": {"key": {"text": key}, "value": {"kind": {"Seq": [ref(n) for n in names]}}}}
                   for key, names in lists.items()]
        return {"files": [{"ast": {"items": [{"Model": {"name": {"text": "m"}, "entries": entries}}]}}]}

    def test_inductive_only_violation_is_out_of_scope(self):
        g = self.graph(invariants=["S::ok"], inductive=["S::zero"])
        rust = backends.annotate({"backend": "rust", "status": "violation", "property": "S::zero",
                                  "trace": [{"n": 0}, {"n": 1}]}, g, "m")
        prod = {"backend": "production", "status": "safe", "ignored": ["inductive"]}
        self.assertEqual(compare.cell(rust, prod, {})["class"], "out_of_scope")

    def test_predicate_also_listed_as_invariant_stays_in_scope(self):
        # Production checks every `invariants` entry, so a safe verdict against a Rust
        # violation of one is a real disagreement even when `inductive` repeats it.
        g = self.graph(invariants=["S::zero"], inductive=["S::zero"])
        rust = backends.annotate({"backend": "rust", "status": "violation", "property": "S::zero",
                                  "trace": [{"n": 0}, {"n": 1}]}, g, "m")
        prod = {"backend": "production", "status": "safe", "ignored": ["inductive"]}
        self.assertEqual(compare.cell(rust, prod, {})["class"], "disagree:verdict")

    def test_production_is_coarse(self):
        rust = o("rust", "deadlock", trace=[{"x": 0}])
        self.assertEqual(compare.cell(rust, o("production", "unsafe"), ATOMS)["class"], "agree")
        self.assertEqual(compare.cell(rust, o("production", "safe", distinct=1, generated=1, depth=1),
                                      ATOMS)["class"], "disagree:verdict")

    def test_counts_on_safe(self):
        rust = o("rust", "safe", distinct=3, generated=5, depth=2, unchecked=[])
        prod = o("production", "safe", distinct=3, generated=6, depth=2)
        self.assertEqual(compare.cell(rust, prod, ATOMS)["class"], "disagree:generated")
        # F0029 reports closure states only; generated and depth are not its fields.
        self.assertEqual(compare.cell(rust, o("f0029", "safe", distinct=3), ATOMS)["class"], "agree")
        self.assertEqual(compare.cell(rust, o("f0029", "safe", distinct=4), ATOMS)["class"], "disagree:distinct")

    def test_every_plant_is_caught(self):
        trace = [{"number": {"i": 0}}, {"number": {"i": 1}}]
        for rust, f in [
            (o("rust", "safe", distinct=3, generated=5, depth=2, unchecked=[]), o("f0029", "safe", distinct=3)),
            (o("rust", "violation", property="S::p", trace=[{"x": 0}, {"x": 1}]),
             o("f0029", "violation", property="S::p", trace=trace)),
        ]:
            self.assertEqual(compare.cell(rust, f, ATOMS)["class"], "agree")
            plants = compare.plants(f)
            self.assertTrue(plants)
            for name, changed in plants:
                self.assertNotEqual(compare.cell(rust, changed, ATOMS)["class"], "agree", name)

    def test_always_refusing_backend_is_never_agreement(self):
        rust = o("rust", "safe", distinct=1, generated=1, depth=1, unchecked=[])
        for status in ("unsupported", "inconclusive", "unknown", "rejected", "error"):
            self.assertNotEqual(compare.cell(rust, o("f0029", status, detail=""), ATOMS)["class"], "agree")


class Witness(unittest.TestCase):
    SOURCE = """struct S { credit: Nat, phase: 0..=3 }
impl S {
    action init() -> S { S { credit: 5, phase: 0 } }
    action next(self) -> S { any { S { credit: 0, phase: 1 }, S { ..self, credit: self.credit - 2 } } }
    fn ok(self) -> Bool { self.phase != 1 }
}
model m {
    init = S::init;
    next = S::next;
    invariants = [S::ok];
    inductive = [S::ok];
}
model m2 {
    init = S::init;
    next = S::next;
    invariants = [S::ok];
}
"""

    @staticmethod
    def graph() -> dict:
        def path(*names):
            return {"kind": {"Path": {"segments": [{"text": n} for n in names]}}}

        def ty(name):
            return {"kind": {"Path": [{"segments": [{"text": name}]}, []]}}
        entries = [{"Set": {"key": {"text": k}, "value": path("S", v)}} for k, v in (("init", "init"), ("next", "next"))]
        fields = [{"name": {"text": "credit"}, "ty": ty("Nat")}, {"name": {"text": "phase"}, "ty": {"kind": {"Range": {}}}}]
        return {"files": [{"ast": {"items": [
            {"Struct": {"name": {"text": "S"}, "fields": fields}},
            {"Model": {"name": {"text": "m"}, "entries": entries}}]}}]}

    def test_derived_program_guards_the_step_and_keeps_one_model(self):
        trace = [{"credit": 5, "phase": 0}, {"credit": 0, "phase": 1}]
        text = witness.derive(self.SOURCE, self.graph(), "m", "S::ok", trace, set())
        self.assertIn("fn witness_before(self) -> Bool { (self.credit == 5 && self.phase == 0) }", text)
        self.assertIn("require self.witness_before();\n        any {", text)
        self.assertIn("require !self.witness_before();", text)
        model = text[text.index("model m {"):]
        self.assertIn("next = S::witness_next;", model)
        self.assertIn("invariants = [S::ok];", model)
        self.assertIn("deadlock = false;", model)
        self.assertNotIn("inductive", model)
        self.assertNotIn("model m2", text)

    def test_atom_values_are_unrenderable(self):
        with self.assertRaises(witness.Unrenderable):
            witness.derive(self.SOURCE, self.graph(), "m", "S::ok",
                           [{"credit": "p1", "phase": 0}], {"p1"})

    def test_negative_and_minimum_integers_render_without_overflow(self):
        self.assertEqual(witness.scalar(-3, set()), "(0 - 2 - 1)")
        self.assertEqual(witness.scalar(-2**63, set()), f"(0 - {2**63 - 1} - 1)")

    def test_only_a_certified_rust_witness_downgrades_the_failure(self):
        rust = {"backend": "rust", "status": "violation", "property": "S::ok", "trace": [{"n": 0}]}
        f = {"backend": "f0029", "status": "fault", "trace": [{"number": {"i": 0}}]}
        self.assertEqual(compare.cell(rust, f, {})["class"], "disagree:failure")
        for status in ("unrenderable: atom", "not certified: fault"):
            self.assertEqual(compare.cell({**rust, "witness": status}, f, {})["class"], "disagree:failure")
        self.assertEqual(compare.cell({**rust, "witness": "validated"}, f, {})["class"], "witness_order")
        prod = {"backend": "production", "status": "unsafe"}
        self.assertEqual(compare.cell({**rust, "witness": "validated"}, prod, {})["class"], "agree")


class Minimizer(unittest.TestCase):
    PROGRAM = """type Port;
struct S { count: Int, flag: Bool }
impl S {
    action init() -> S { S { count: 0, flag: false } }
    action inc(self) -> S {
        require self.count < 3;
        S { ..self, count: self.count + 1 }
    }
    action toggle(self) -> S { S { ..self, flag: !self.flag } }
    fn ok(self) -> Bool { self.count <= 3 }
    fn quiet(self) -> Bool { !self.flag }
    action next(self) -> S { any { self.inc(), self.toggle() } }
}
model m {
    type Port = {p1, p2};
    init = S::init;
    next = S::next;
    invariants = [S::ok, S::quiet];
}
"""

    def test_planted_disagreement_shrinks_and_keeps_its_witness(self):
        # A planted "bug": a checker that misreads any program toggling a flag.
        def holds(text: str) -> bool:
            return "!self.flag" in text and "model m" in text and text.count("{") == text.count("}")

        small, calls = shrink.shrink(self.PROGRAM, holds, budget=400)
        self.assertTrue(holds(small))
        self.assertLess(len(small.splitlines()), len(self.PROGRAM.splitlines()) - 6)
        self.assertNotIn("inc", small)
        self.assertLessEqual(calls, 400)

    def test_budget_is_respected(self):
        calls = []

        def holds(text: str) -> bool:
            calls.append(text)
            return False

        _, used = shrink.shrink(self.PROGRAM, holds, budget=5)
        self.assertEqual(used, 5)
        self.assertEqual(len(calls), 5)

    def test_keep_filter_is_not_charged(self):
        charged = []

        def holds(text: str) -> bool:
            charged.append(text)
            return "!self.flag" in text

        small, used = shrink.shrink(self.PROGRAM, holds, budget=400,
                                    keep=lambda text: "model m" in text and "invariants" in text)
        self.assertEqual(used, len(charged))
        self.assertTrue(all("invariants" in t for t in charged))
        self.assertIn("invariants", small)

    def test_any_arms_drop(self):
        line = "    action next(self) -> S { any { self.inc(), self.toggle() } }"
        got = shrink.list_candidates(line)
        self.assertIn("    action next(self) -> S { any { self.toggle() } }", got)
        self.assertIn("    action next(self) -> S { self.inc() }", got)


if __name__ == "__main__":
    unittest.main()
