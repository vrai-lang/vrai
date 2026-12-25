"""Run with `just hosted-test`. The claims are the committed ones, changed one thing at a time."""
import copy
import csv
import json
import runpy
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
merge = runpy.run_path(str(HERE / "merge.py"))
hosted = runpy.run_path(str(HERE / "hosted.py"))
corpus = merge["harness"]()
T = merge["table"]
ADMIT, CERT, SYM = T("v11/v11_coverage.tsv"), T("v11_cert/v11_cert_coverage.tsv"), T("v11_sym/results.tsv")
TARGETS, CLI, BOUNDS = T("v11_sym/targets.tsv"), T("cli/corpus.tsv"), T("ledger/bounds.tsv")
FREE, PINS = T("v11_load/v11_load_coverage.tsv"), merge["start_free"]["pins"]()
CLAIMS = merge["read_claims"]()

# A source that `v11` refuses, with requests and a `behavior` block; one with only states; one about assumptions.
FAIR = ("spock/examples/effects/token_ring.spock", "live")
PLAIN = ("spock/examples/effects/token_ring.spock", "bag")
ASSUMED = next(k for k, c in CLAIMS.items() if c["result"]["status"] == "assumptions-checked")
# A source that a lane reads and in which a property fails, although every state is safe.
FAILS = next(k for k, c in CLAIMS.items() if "propertyFalse" in (c["result"].get("failure") or {}))


def merged(key: tuple[str, str], claim: dict | None, **cli: str) -> dict:
    sym = SYM.get(key, {}) if TARGETS.get(key, {}).get("adds", "-") == "-" else {}
    return merge["merge"](key, ADMIT[key], CERT.get(key, {}), sym, CLI[key] | cli, BOUNDS.get(key, {}),
                          FREE.get(key, {}), PINS[key[0]], claim, corpus)


def changed(key: tuple[str, str], **result: object) -> dict:
    claim = copy.deepcopy(CLAIMS[key])
    claim["result"] = {k: v for k, v in (claim["result"] | result).items() if v is not None}
    return claim


class Refused(unittest.TestCase):
    def rejected(self, key: tuple[str, str], claim: dict | None, **cli: str) -> None:
        with self.assertRaises(SystemExit):
            merged(key, claim, **cli)

    def test_a_conclusion_with_its_claim_is_counted_and_the_source_stays_refused(self) -> None:
        for key in (FAIR, PLAIN, ASSUMED):
            with self.subTest(key=key):
                row = merged(key, CLAIMS[key])
                self.assertEqual((row["outcome"], row["cli"]), ("refused", CLAIMS[key]["result"]["status"]))

    def test_a_statement_of_the_same_reader_does_not_override_the_refusal(self) -> None:
        for name in ("Source", "Step", "Refine", "Temporal", "FairRefine", "Behavior", "Orbit", "Ranking", "Language"):
            for key in (FAIR, PLAIN, ASSUMED):
                receipt = CLAIMS[key]["result"]["receipt"] | dict(statement=f"{name}StatementV11.Claim")
                with self.subTest(name=name, key=key), self.assertRaisesRegex(SystemExit, "v11 refuses"):
                    merged(key, changed(key, receipt=receipt))

    def test_a_statement_that_reads_more_needs_the_part_that_it_is_about(self) -> None:
        for key, part in [(PLAIN, "imports"), (FAIR, "behavior"), (FAIR, "imports")]:
            claim = changed(key, **{part: None})
            if key == FAIR and part == "imports":
                claim["result"].pop("handlers", None)
            with self.subTest(part=part), self.assertRaises(SystemExit):
                merged(key, claim)

    def test_a_source_that_the_reader_of_v11_reads_is_a_refusal_to_settle_in_that_lane(self) -> None:
        # A conclusion by `SourceStatementV11` over a row that says `v11` refuses: here the row is made to say so.
        key = next(k for k, c in CLAIMS.items() if ADMIT[k]["outcome"] == "safe" and not CERT.get(k)
                   and c["result"]["receipt"]["statement"] == "SourceStatementV11.Claim" and k not in SYM)
        refused = ADMIT[key] | dict(outcome="refused", scope="-", exclusions="-", constraints="-", states="-",
                                    failure="-", detail="gap: type at 1", agreement="-")
        with self.assertRaisesRegex(SystemExit, "v11 refuses"):
            merge["merge"](key, refused, {}, {}, CLI[key], {}, {}, PINS[key[0]], CLAIMS[key], corpus)

    def test_a_conclusion_without_a_claim_is_rejected(self) -> None:
        for key in (FAIR, PLAIN, ASSUMED, FAILS):
            with self.subTest(key=key):
                self.rejected(key, None)

    def test_a_claim_that_says_something_else_than_corpus_tsv_is_rejected(self) -> None:
        self.rejected(PLAIN, changed(PLAIN, engine="induction"))
        self.rejected(PLAIN, CLAIMS[PLAIN], status="verified-projected")

    def test_the_ordinary_check_has_to_agree(self) -> None:
        for said in ("not asked", "FAILED AssertionError", "symbolic, too large for the ordinary check", ""):
            with self.subTest(said=said):
                self.rejected(PLAIN, CLAIMS[PLAIN] | dict(ordinary=said))

    def test_the_checks_of_the_requests_apply(self) -> None:
        block = CLAIMS[FAIR]["result"]["behavior"]
        for name, claim in [("no block", changed(FAIR, behavior=None)),
                            ("no requests in it", changed(FAIR, behavior=block | dict(requests=[]))),
                            ("a failing loop", changed(FAIR, behavior=block | dict(lasso={})))]:
            with self.subTest(name):
                self.rejected(FAIR, claim)

    def test_the_status_has_to_be_one_and_fit_its_failure(self) -> None:
        self.rejected(PLAIN, changed(PLAIN, status="proved"), status="proved")
        failure = dict(predicateFalse=dict(slot=0))
        self.rejected(PLAIN, changed(PLAIN, failure=failure), failure=json.dumps(failure))

    def test_a_property_that_fails_on_a_safe_row_needs_its_block(self) -> None:
        self.assertEqual(merged(FAILS, CLAIMS[FAILS])["cli"], "refuted")
        block = next(name for name in ("temporal", "behavior") if name in CLAIMS[FAILS]["result"])
        self.rejected(FAILS, changed(FAILS, **{block: None}))

    def test_a_model_that_only_loads_takes_no_conclusion(self) -> None:
        key = next(k for k, r in ADMIT.items() if r["outcome"] == "loaded" and not CERT.get(k) and not SYM.get(k))
        claim = CLAIMS[PLAIN] | dict(entry=key[0], model=key[1])
        said = dict(zip(corpus["COLUMNS"], map(str, corpus["cells"](key, dict(result=claim["result"], ms="-"), "-"))))
        self.rejected(key, claim, **said)

    def test_every_conclusion_of_the_ledger_has_one_claim_and_no_other_row_has_one(self) -> None:
        self.assertEqual({k for k, r in CLI.items() if r["status"] not in ("unverified", "not-run")}, set(CLAIMS))


class Record(unittest.TestCase):
    def test_a_baseline_that_lacks_a_row_is_not_recorded(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(SystemExit, "no result for"):
                hosted["record"](Path(tmp))


if __name__ == "__main__":
    unittest.main()
