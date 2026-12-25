"""Forged and mislabelled rows. The merge must refuse each, and an honest row must count as no verdict."""
import runpy
import unittest
from pathlib import Path

FRONTEND = Path(__file__).resolve().parent.parent
merge = runpy.run_path(str(FRONTEND / "ledger/merge.py"))
rows = merge["start_free"]
OUTCOME = rows["OUTCOME"]
SIX = ("spock/specs/ewd998.spock", "six")
FIVE = ("spock/specs/ewd998.spock", "five")  # `v11` loads this one and counts its starts
SOLVED = ("spock/specs/binary_search.spock", "five_values")  # `resource` in `v11`, proved by `v11_sym`


class Rows(unittest.TestCase):
    def setUp(self) -> None:
        table = merge["table"]
        self.lanes = [table(p) for p in ("v11/v11_coverage.tsv", "v11_cert/v11_cert_coverage.tsv",
                                         "v11_sym/results.tsv", "cli/corpus.tsv", "ledger/bounds.tsv")]
        self.free = table("v11_load/v11_load_coverage.tsv")
        self.pins = rows["pins"]()
        self.claims, self.corpus = merge["read_claims"](), merge["harness"]()

    def merged(self, key: tuple[str, str], free: dict[str, str], **lanes: dict[str, str]) -> dict[str, str]:
        """The merged row of a model, from this start-free row and with these rows for other lanes."""
        found = {name: lane.get(key, {}) for name, lane in zip(("admit", "cert", "sym", "cli", "bound"), self.lanes)}
        return merge["merge"](key, *(found | lanes).values(), free, self.pins[key[0]], self.claims.get(key),
                              self.corpus)

    def refused(self, why: str, key: tuple[str, str], free: dict[str, str], **lanes: dict[str, str]) -> None:
        with self.assertRaisesRegex(SystemExit, why):
            self.merged(key, free, **lanes)

    def as_row(self, key: tuple[str, str]) -> dict[str, str]:
        """The row of the ledger, made to look as if it were about another model."""
        admit, pin = self.lanes[0][key], self.pins[key[0]]
        return self.free[SIX] | {c: admit[c] for c in ("entry", "model", "scope", "exclusions", "constraints")} | {
            c: pin[c] for c in ("source_sha256", "graph_sha256")}

    def test_an_honest_row_is_no_verdict_and_no_load(self) -> None:
        for key, row in self.free.items():
            with self.subTest(key):
                found = self.merged(key, row)
                self.assertEqual((found["outcome"], found["proved_by"], found["failure"]), (OUTCOME, "-", "-"))
        self.assertNotIn(OUTCOME, merge["DONE"] | merge["CONCLUDED"].keys() | {"loaded"})

    def test_the_counts_of_the_ledger_do_not_change(self) -> None:
        def verdicts(found: list[dict[str, str]]) -> list[dict[str, str]]:
            return [r for r in found if r["outcome"] in merge["DONE"] or r["proved_by"] != "-"]

        found = merge["merged"]()
        without = [self.merged(key, {}) for key in self.lanes[0] if key not in self.free]
        self.assertEqual(len(without) + len(self.free), 294)
        self.assertEqual(verdicts(found), verdicts(without))
        self.assertEqual(sum(r["outcome"] == "loaded" for r in found), sum(r["outcome"] == "loaded" for r in without))
        self.assertEqual({(r["entry"], r["model"]) for r in found if r["outcome"] == OUTCOME}, self.free.keys())

    def test_another_outcome_is_refused(self) -> None:
        for outcome in ("loaded", "safe", "violation", "resource", "deferred", "-", ""):
            with self.subTest(outcome):
                self.refused("cannot say", SIX, self.free[SIX] | dict(outcome=outcome))

    def test_a_count_of_starts_or_of_states_is_refused(self) -> None:
        for starts in ("24576", "0", ""):
            self.refused("has a count of starts", SIX, self.free[SIX] | dict(starts=starts))
        self.refused("unexpected columns", SIX, self.free[SIX] | dict(states="24576"))

    def test_a_row_without_an_audited_root_is_refused(self) -> None:
        for roots in ("0", "-", ""):
            self.refused("no audited root", SIX, self.free[SIX] | dict(audit_roots=roots))

    def test_a_row_that_hides_what_the_source_sets_is_refused(self) -> None:
        for change in (dict(constraints="-"), dict(exclusions="-"), dict(scope="full"),
                       dict(scope="full", exclusions="-"), dict(model="five")):
            with self.subTest(change):
                self.refused("another model or scope", SIX, self.free[SIX] | change)

    def test_a_row_about_another_source_is_refused(self) -> None:
        for column in ("source_sha256", "graph_sha256"):
            self.refused("about another source", SIX, self.free[SIX] | {column: "0" * 64})

    def test_a_row_for_a_model_with_a_counted_load_or_a_refusal_is_refused(self) -> None:
        refusal = next(k for k, r in self.lanes[0].items() if r["outcome"] == "refused")
        self.refused("v11 says loaded", FIVE, self.as_row(FIVE))
        self.refused("v11 says refused", refusal, self.as_row(refusal))

    def test_no_proof_lane_can_give_this_outcome(self) -> None:
        forged = self.lanes[0][SIX] | dict(outcome=OUTCOME)
        self.refused(f"v11 cannot say {OUTCOME}", SIX, {}, admit=forged)
        self.refused(f"v11 cannot say {OUTCOME}", SIX, self.free[SIX], admit=forged)
        self.refused(f"v11_cert cannot say {OUTCOME}", SIX, {}, cert=forged)
        self.refused(f"v11_sym cannot say {OUTCOME}", SIX, {}, sym=forged)

    def test_the_cli_cannot_conclude_from_it(self) -> None:
        for status in ("verified-full", "verified-projected", "refuted"):
            self.refused("the CLI says", SIX, self.free[SIX],
                         cli=self.lanes[3][SIX] | dict(status=status, pending="[]", omitted="[]", failure="null"))

    def test_a_verdict_of_a_proof_lane_wins(self) -> None:
        found = self.merged(SOLVED, self.as_row(SOLVED))
        self.assertEqual((found["outcome"], found["proved_by"]), ("safe", "v11_sym"))


if __name__ == "__main__":
    unittest.main()
