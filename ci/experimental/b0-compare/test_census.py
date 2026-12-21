"""Controls for the all-blockers producer, on the disclosed swap fixture and its mutations."""
from pathlib import Path
import unittest

import census

HERE = Path(__file__).resolve().parent
BASE = (HERE / "controls/b0_swap.spock").read_text()


def identity(settings=None, graph=None, bases=()):
    names = ["init", "next", "invariants", "deadlock"] if settings is None else settings
    return dict(entry="x.spock", model="three_rms", base_chain=list(bases),
                graph=graph or [dict(path="x.spock", imports=[])],
                settings=[dict(entry="Set", name=n, items=["false"] if n == "deadlock" else [], origin="three_rms", value="")
                          for n in names])


def run(text, **kw):
    return census.classify("current", identity(**kw), {"x.spock": text.encode()})


class Census(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
