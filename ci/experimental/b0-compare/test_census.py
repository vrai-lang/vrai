"""Controls for the all-blockers producer, on the disclosed swap fixture and its mutations."""
from pathlib import Path
import unittest

import census

HERE = Path(__file__).resolve().parent
BASE = (HERE / "controls/b0_swap.spock").read_text()


# ci/baseline/inventory.py keeps spec and refines as their own entry kinds, never as Set.
ENTRY = {"spec": "Spec", "refines": "Refines"}


def identity(settings=None, graph=None, bases=()):
    names = ["init", "next", "invariants", "deadlock"] if settings is None else settings
    items = dict(deadlock=["false"], invariants=["Lamps::exclusive", "Lamps::daylight"])
    return dict(entry="x.spock", model="three_rms", base_chain=list(bases),
                graph=graph or [dict(path="x.spock", imports=[])],
                settings=[dict(entry=ENTRY.get(n, "Set"), name=n, items=items.get(n, []), origin="three_rms", value="")
                          for n in names])


def run(text, **kw):
    return census.classify("current", identity(**kw), {"x.spock": text.encode()})


class Census(unittest.TestCase):
    def test_spec_and_refines_entries_are_blockers(self) -> None:
        base = ["init", "next", "invariants", "deadlock"]
        self.assertIn("setting-spec", run(BASE, settings=base + ["spec"])["blockers"])
        self.assertIn("setting-refinement", run(BASE, settings=base + ["refines"])["blockers"])

    def test_decision_keys_match_catalog(self) -> None:
        cat, d = census.catalog(), run(BASE)
        self.assertEqual(set(d["exact"]), set(cat["exact"]))
        self.assertEqual(set(d["opportunities"]), set(cat["opportunities"]))
        self.assertLessEqual(set(d["blockers"]), set(cat["blockers"]))
        self.assertEqual(d["blockers"], sorted(d["blockers"]))

    def test_fixture_has_no_blockers(self) -> None:
        d = run(BASE)
        self.assertEqual((d["exact"]["b0"], d["blockers"]), (True, []))

    def test_all_blockers_not_just_first(self) -> None:
        text = BASE.replace("east: Bool", "east: Int") + "\nenum Color { Red }\nconst N: Int = 3;"
        d = run(text, settings=["init", "next", "invariants", "fairness"])
        self.assertFalse(d["exact"]["b0"])
        for b in ("field-int", "item-enum", "item-const-unused", "setting-fairness", "setting-deadlock-checking"):
            self.assertIn(b, d["blockers"])

    def test_harmless_only_is_an_estimate_not_exact(self) -> None:
        d = run(BASE + "\nconst N: Int = 3;")
        self.assertFalse(d["exact"]["b0"])
        self.assertEqual(d["blockers"], ["item-const-unused"])
        self.assertTrue(d["opportunities"]["b0-minus-harmless"])

    def test_marginal_extension_needs_every_blocker_covered(self) -> None:
        d = run(BASE.replace("east: Bool", "east: Int"), settings=["init", "next", "invariants", "deadlock", "fairness"])
        self.assertFalse(d["opportunities"]["b0-plus-int-fields"])

    def test_empty_explicit_invariants_is_a_blocker(self) -> None:
        d = run(BASE, settings=["init", "next", "deadlock"])
        self.assertEqual(d["blockers"], ["setting-invariants-absent"])
        ident = identity()
        for s in ident["settings"]:
            if s["name"] == "invariants":
                s.update(items=[], value="[]")
        text = BASE.replace("[Lamps::exclusive, Lamps::exclusive, Lamps::daylight]", "[]")
        d = census.classify("current", ident, {"x.spock": text.encode()})
        self.assertFalse(d["exact"]["b0"])
        self.assertEqual(d["blockers"], ["setting-invariants-shape"])

    def test_invariant_entry_that_is_not_record_member_is_a_blocker(self) -> None:
        ident = identity()
        for s in ident["settings"]:
            if s["name"] == "invariants":
                s["items"] = ["Lamps::exclusive", "all_safe"]
        d = census.classify("current", ident, {"x.spock": BASE.encode()})
        self.assertIn("setting-invariants-shape", d["blockers"])

    def test_header_that_is_not_the_plain_selected_model_is_a_blocker(self) -> None:
        for text in (BASE.replace("model three_rms", "model other_name"), BASE.replace("model three_rms", "model three_rms : Base"),
                     BASE.replace("model three_rms", "model")):
            d = run(text)
            self.assertIn("model-header-not-plain", d["blockers"], text[:60])
        self.assertIn("model-header-not-plain", run(BASE, bases=["Base"])["blockers"])

    def test_plain_header_is_not_flagged_even_with_other_models(self) -> None:
        d = run(BASE + "\nmodel unrelated {\n    init = Lamps::start;\n}\n")
        self.assertNotIn("model-header-not-plain", d["blockers"])

    def test_unparsed_entry_does_not_claim_a_header_verdict(self) -> None:
        d = run(BASE + " `")
        self.assertIn("unparsed-file", d["blockers"])
        self.assertNotIn("model-header-not-plain", d["blockers"])


def probes() -> list[dict]:
    """One decision per construct; together they must reach every catalog blocker."""
    base_settings = ["init", "next", "invariants", "deadlock"]
    out = [run(BASE.replace("east: Bool", f"east: {ty}")) for ty in ("Int", "Set<Int>", "Map<Int, Int>", "Seq<Int>", "Option<Int>", "(Int, Int)", "Color")]
    out += [run(BASE + "\n" + extra) for extra in (
        "enum Color { Red }", "const N: Int = 3;", "const N: Int = 3; fn f() -> Int { N }", "type T = Int;",
        "type T = Int; fn g() -> T { 1 }", "trait Tr { }", "use a::b;", "spec s { }", "fn free() -> Int { 1 }", "static Z: Int = 1;")]
    out.append(run(BASE.replace("struct Lamps", "#[derive(Clone)]\nstruct Lamps")))
    out.append(run(BASE, settings=["init", "next", "invariants"]))
    out += [run(BASE, settings=base_settings + [name]) for name in census.SETTING_BLOCKERS]
    out += [run(BASE, settings=base_settings + ["foo"]), run(BASE, settings=["next", "invariants", "deadlock"])]
    ident = identity()
    ident["settings"].append(dict(entry="Const", name="N", items=[], origin="three_rms", value=""))
    out.append(census.classify("current", ident, {"x.spock": BASE.encode()}))
    for body in ("exists", "[", "<", "if", "||"):
        out.append(run(BASE.replace("self.east && self.west) && self.east)", f"self.east && self.west) && {body})", 1)))
    out.append(run(BASE.replace("fn daylight(self)", "fn daylight(self, k: Bool)")))
    two = dict(identity(), graph=[dict(path="x.spock", imports=["y.spock"]), dict(path="y.spock", imports=[])])
    out.append(census.classify("current", two, {"x.spock": BASE.encode(), "y.spock": b"`"}))
    out.append(run(BASE, bases=["Base"]))
    out.append(run(BASE.replace("model three_rms", "model other")))
    out.append(run(BASE, settings=["init", "next", "deadlock"]))
    out.append(run(BASE.replace("&& self.east)", "&& &self.east)", 1)))
    empty = identity()
    for s in empty["settings"]:
        if s["name"] == "invariants":
            s["items"] = []
    out.append(census.classify("current", empty, {"x.spock": BASE.encode()}))
    key = sorted(census.STRICT_FAIRNESS_CURRENT)[0]
    out.append(census.classify("current", dict(identity(), entry=key[0], model=key[1], source_sha256=key[2]),
                               {key[0]: BASE.encode()}))
    return out


class Coverage(unittest.TestCase):
    def test_every_catalog_blocker_can_be_emitted(self) -> None:
        reached = {b for d in probes() for b in d["blockers"]}
        self.assertEqual(sorted(set(census.catalog()["blockers"]) - reached), [])


if __name__ == "__main__":
    unittest.main()
