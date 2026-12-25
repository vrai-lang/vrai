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


def forged(key: tuple[str, str], drop: tuple[str, ...] = (), **result: object) -> None:
    """Merge a claim with these changes, beside a corpus.tsv row that says the same, so that only its evidence can
    stop it. A value of None is kept, as a result that says null would be."""
    claim = copy.deepcopy(CLAIMS[key])
    claim["result"] = {k: v for k, v in (claim["result"] | result).items() if k not in drop}
    cells = corpus["cells"](key, dict(result=claim["result"], ms="-"), "-")
    merged(key, claim, **dict(zip(corpus["COLUMNS"], map(str, cells))))


def model(name: str) -> tuple[str, str]:
    stem, _, wanted = name.partition("::")
    return next(k for k in CLAIMS if Path(k[0]).stem == stem and k[1] == wanted)


AT = dict(position=999, index=999)
SLOT = dict(slot=0)
STEPS, MAPS, ORBIT = (model(n) for n in ("seat_reservations::first_booking_wins", "alternating_bit::two_data",
                                         "museum_capacity::ticketed_entry"))
NO_STEPS, BAG = model("history_idioms::clean_native"), model("token_ring::bag")


class Forged(unittest.TestCase):
    """Each is a claim that no run printed. All have to stop the merge."""

    def test_no_forged_claim_is_counted(self) -> None:
        refuted = dict(status="refuted", states=1)
        scope = dict(omitted=[], constraints=[], pending=[])
        cases = [(f"a property without its block, beside {name}", key, (), refuted | dict(failure=dict(propertyFalse=AT)))
                 for name, key in [("step properties", STEPS), ("refinements", MAPS), ("a symmetry", ORBIT)]]
        stale = CLAIMS[FAILS]["result"]["failure"]
        cases += [
            ("two failures of a property row", FAILS, (), dict(failure=stale | dict(predicateFalse=SLOT))),
            ("two failures of a step row", STEPS, (),
             refuted | dict(failure=dict(stepPropertyFalse=SLOT, predicateFalse=SLOT))),
            ("a step property that is not listed", NO_STEPS, (),
             refuted | dict(failure=dict(stepPropertyFalse=dict(slot=999)))),
        ]
        cases += [(f"a refused source refuted by {failure!r}", BAG, (), refuted | dict(failure=failure, scope=scope))
                  for failure in (None, {}, "bogus", dict(fairnessFalse={}), dict(predicateFalse={}),
                                  dict(predicateFalse=dict(slot=-1)), dict(predicateFalse=SLOT, propertyFalse={}))]
        cases += [("a refutation of no states", BAG, (),
                   dict(status="refuted", states=0, scope=scope, failure=dict(predicateFalse=SLOT))),
                  ("a result with a part that no claim has", BAG, (), dict(proof="trust me")),
                  ("assumptions, of a model with states", BAG, ("imports", "handlers"),
                   dict(assumptions=[], receipt=CLAIMS[ASSUMED]["result"]["receipt"])),
                  ("imports that name nothing", BAG, (), dict(imports=[])),
                  ("handlers that name nothing", model("init_order::m"), (), dict(handlers=[])),
                  ("an assumption that fails in no way", ASSUMED, (),
                   dict(status="assumptions-refuted", failure=dict(bogus=999))),
                  ("an assumption that is not there", ASSUMED, (),
                   dict(status="assumptions-refuted", failure=dict(false=999))),
                  ("the receipt of another request", FAIR, (),
                   dict(behavior=CLAIMS[FAIR]["result"]["behavior"] | dict(request="0" * 64)))]
        for name, key, drop, result in cases:
            with self.subTest(name), self.assertRaises(SystemExit):
                forged(key, drop, **result)


class Record(unittest.TestCase):
    def test_a_baseline_that_lacks_a_row_is_not_recorded(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(SystemExit, "no result for"):
                hosted["record"](Path(tmp))


if __name__ == "__main__":
    unittest.main()
