"""Controls for the static rule. The fixture is the disclosed B0 swap example, not a corpus identity."""
from pathlib import Path
import unittest

import eligibility as e

HERE = Path(__file__).resolve().parent
BASE = (HERE / "controls/b0_swap.spock").read_text()
GRAPH = [dict(path="x.spock", imports=[])]


def check(text: str, model: str = "three_rms", graph=GRAPH, bases=()) -> tuple[bool, str]:
    ok, clause, _ = e.eligibility("x.spock", graph, list(bases), model, text.encode())
    return ok, clause


class Rule(unittest.TestCase):
    def test_fixture_is_eligible(self) -> None:
        self.assertEqual(check(BASE), (True, ""))

    def test_item_order_and_whitespace_do_not_matter(self) -> None:
        self.assertEqual(check(BASE.split("\n", 1)[1].replace("\n", " ")), (True, ""))

    def test_each_mutation_names_its_clause(self) -> None:
        cases = {
            "G2-items": [BASE + "\ntype T;", BASE.replace("impl Lamps", "trait Lamps")],
            "G4-field-type": [BASE.replace("east: Bool", "east: Int")],
            "G4-record": [BASE.replace("west: Bool,\n    east: Bool,", ""), BASE.replace("struct Lamps","#[derive(Eq)]\nstruct Lamps")],
            "G6-settings": [BASE.replace("deadlock = false;", ""), BASE.replace("init = Lamps::start;", "spec = main;")],
            "G6-deadlock": [BASE.replace("deadlock = false", "deadlock = true")],
            "G6-invariants": [BASE.replace("[Lamps::exclusive, Lamps::exclusive, Lamps::daylight]", "[]")],
            "G8-init-literal": [BASE.replace("west: false", "west: !true")],
            "G8-assignment": [BASE.replace("Lamps { east: self.west, west: self.east }", "Self { ..self }")],
            "G8-missing-field": [BASE.replace("Lamps { east: self.west, west: self.east }", "Lamps { east: self.west }")],
            "G9-expression": [BASE.replace("self.east\n", "self.east || self.west\n")],
            "G9-unknown-field": [BASE.replace("self.east\n", "self.north\n")],
            "G7-signature": [BASE.replace("fn daylight(self) -> Bool", "fn daylight(&self) -> Bool")],
        }
        for clause, texts in cases.items():
            for text in texts:
                self.assertEqual(check(text), (False, clause), text)

    def test_model_named_like_record(self) -> None:
        self.assertEqual(check(BASE.replace("three_rms", "Lamps"), model="Lamps"), (False, "G3-names"))

    def test_graph_clauses(self) -> None:
        self.assertEqual(check(BASE, graph=GRAPH * 2), (False, "G1-graph"))
        self.assertEqual(check(BASE, graph=[dict(path="x.spock", imports=["a"])]), (False, "G1-graph"))
        self.assertEqual(check(BASE, bases=["b"]), (False, "G1-graph"))

    def test_based_or_misnamed_model(self) -> None:
        self.assertEqual(check(BASE, model="other"), (False, "G3-model-header"))


if __name__ == "__main__":
    unittest.main()
