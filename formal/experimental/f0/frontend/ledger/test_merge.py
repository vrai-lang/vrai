"""Run with `just hosted-test`. The claims are the committed ones, changed one thing at a time."""
import contextlib
import copy
import csv
import io
import json
import os
import runpy
import subprocess
import tempfile
import unittest
from collections import Counter
from collections.abc import Callable
from unittest import mock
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
        lasso = CLAIMS[FAILS]["result"]["temporal"]["lasso"]
        said = CLAIMS[FAILS]["result"]["temporal"]
        partial = next(k for k, c in CLAIMS.items()
                       if c["result"]["status"] == "verified-projected" and c["result"]["engine"] == "finite")
        cases += [("a projected claim with an empty scope", partial, (), dict(scope={})),
                  ("assumptions that are no list", ASSUMED, (), dict(assumptions="x")),
                  ("a loop that does not say where it goes back", FAILS, (),
                   dict(temporal=said | dict(lasso={k: v for k, v in lasso.items() if k != "back"}))),
                  ("a loop whose states are no list", FAILS, (),
                   dict(temporal=said | dict(lasso=lasso | dict(states="x" * len(lasso["states"])))))]
        for name, key, drop, result in cases:
            with self.subTest(name), self.assertRaises(SystemExit):
                forged(key, drop, **result)


LISTED = next(k for k, c in CLAIMS.items() if c["assisted"])
HEAD = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()


class Assisted(unittest.TestCase):
    """A conclusion that needed a row of cli/symbolic.tsv is kept, and is in no automatic total."""

    def test_the_marked_rows_of_the_ledger_are_those_of_the_claims(self) -> None:
        marked = {(r["entry"], r["model"]) for r in merge["merged"]() if r["assisted"] == merge["TABLE"]}
        self.assertEqual(marked, {k for k, c in CLAIMS.items() if c["assisted"]})
        self.assertEqual(len(marked), 22)
        self.assertEqual({CLAIMS[k]["result"]["engine"] for k in marked}, {"induction"})

    def test_the_totals_say_both_numbers(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rows = merge["merged"]()
            merge["report"](rows, merge["committed_rows"](rows))
        self.assertIn("C10 automatic 190, with 22 hand-assisted 212", out.getvalue())
        self.assertIn("CLI leaves out nothing, automatic 73, with hand-assisted 83", out.getvalue())

    def test_a_claim_has_to_say_whether_it_was_assisted(self) -> None:
        for said in (None, "no", 0, 1):
            claim = CLAIMS[PLAIN] | dict(assisted=said)
            if said is None:
                del claim["assisted"]
            with self.subTest(said=said), self.assertRaisesRegex(SystemExit, "assisted"):
                merged(PLAIN, claim)

    def test_a_model_that_the_table_lists_cannot_be_counted_as_automatic(self) -> None:
        listing = corpus | dict(HINTED={LISTED})
        for assisted, mark in [(True, merge["TABLE"]), (False, None)]:
            claim = CLAIMS[LISTED] | dict(assisted=assisted)
            sym = SYM.get(LISTED, {}) if TARGETS.get(LISTED, {}).get("adds", "-") == "-" else {}
            given = (LISTED, ADMIT[LISTED], CERT.get(LISTED, {}), sym, CLI[LISTED], BOUNDS.get(LISTED, {}),
                     FREE.get(LISTED, {}), PINS[LISTED[0]], claim, listing)
            if mark:
                self.assertEqual(merge["merge"](*given)["assisted"], mark)
            else:
                with self.assertRaisesRegex(SystemExit, "assisted"):
                    merge["merge"](*given)

    def test_the_table_is_read_at_the_commit_that_ran(self) -> None:
        here, found = HERE.parent / "cli" / merge["TABLE"], merge["hinted"](HEAD)
        # Once the table is deleted, the commit of HEAD may still have it, so there is nothing to compare with.
        if here.exists():
            self.assertEqual(found, merge["listed"](here.read_text()))
        with self.assertRaisesRegex(SystemExit, "not in this repository"):
            merge["hinted"]("0" * 40)


def reported() -> str:
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rows = merge["merged"]()
        merge["report"](rows, merge["committed_rows"](rows))
    return out.getvalue()


class Method(unittest.TestCase):
    """How a conclusion was proved is a column of its own, beside whether a hint assisted it."""

    def test_the_method_is_that_of_the_engine_and_no_induction_is_general_yet(self) -> None:
        for row in merge["merged"]():
            claim = CLAIMS.get((row["entry"], row["model"]))
            engine = claim["result"].get("engine") if claim else None
            self.assertEqual(row["method"], {"finite": "finite", "induction": "unclassified", None: "-"}[engine], row)

    def test_the_totals_are_disjoint_and_sum_to_the_census(self) -> None:
        found = merge["totals"](merge["merged"]())
        self.assertEqual(sum(found.values()), 294)
        by_outcome = Counter()
        for (outcome, _, _), count in found.items():
            by_outcome[outcome] += count
        self.assertEqual(by_outcome, dict(full=80, constrained=3, projected=70, refuted=52, assumptions=7, none=82))
        self.assertEqual(found["full", "finite", "-"], 71)
        self.assertEqual(found["full", "unclassified", "symbolic.tsv"], 9)

    def test_the_headline_counts_the_committed_records_alone(self) -> None:
        with (HERE / "general.tsv").open(newline="") as f:
            proofs = sum(r["counted"] == "yes" for r in csv.DictReader(f, delimiter="\t"))
        # At a time before any artifact expires, so that the test does not turn with the calendar.
        with mock.patch.dict(merge["report"].__globals__, now=lambda: "2000-01-01T00:00:00Z"):
            self.assertIn(f"HEADLINE automatic general Full proofs: {proofs}\n", reported())

    def test_lane_proofs_that_rest_on_a_per_model_setting_are_shown_apart(self) -> None:
        out = reported()
        self.assertIn("L10 229 of 294: with neither kind of help 208, only v11_cert by the default method 9, only "
                      "v11_cert by a method that models.tsv alone picks 1, only hand-hinted v11_sym 11, only both 0\n",
                      out)
        self.assertIn("F10 54: with neither kind of help 50, only v11_cert by the default method 2, only v11_cert by "
                      "a method that models.tsv alone picks 0, only hand-hinted v11_sym 2, only both 0\n", out)

    def test_each_row_says_which_lanes_had_help(self) -> None:
        rows = {(r["entry"].rpartition("/")[2], r["model"]): r["lane_help"] for r in merge["merged"]()}
        self.assertEqual(rows["bcast_byz.spock", "no_bcast"], "v11_cert:table")
        self.assertEqual(rows["braf.spock", "braf"], "v11_cert:default")
        self.assertEqual(rows["chameneos.spock", "four"], "v11_sym:hint")
        self.assertEqual(rows["simple_regular.spock", "eight"], "-")


class Attempts(unittest.TestCase):
    """One row for each attempt that a run recorded, with what it cost."""

    def test_a_projected_result_keeps_its_route_when_the_log_explains_the_omissions(self) -> None:
        key, claim = next((k, c) for k, c in CLAIMS.items() if c["result"]["status"] == "verified-projected"
                          and c["result"]["engine"] == "induction")
        result = claim["result"]
        stage = dict(cpu_s=2.0, processes=1, peak_mb=9)
        log = dict(status=result["status"], statement=result["receipt"]["statement"],
                   reason="projected by induction", omitted=result["scope"]["omitted"],
                   route="proposed", proposal=stage, replay=stage, audit=stage)
        other = dict(log, route="whole", reason="projected by replay",
                     omitted=[*log["omitted"], ["properties", 42]])
        run = dict(result=result, ordinary=claim["ordinary"], commit=claim["commit"], ms=5, attempts=[log, other])
        first, last = merge["attempts_of"](key, run, False, corpus)
        self.assertEqual((first["route"], last["route"]), ("whole", "proposed"))
        self.assertEqual(first["reason"], "projected by replay")

    def test_every_identity_has_its_attempt(self) -> None:
        found = merge["read_attempts"]()
        self.assertEqual(set(found), set(CLI))
        for key, rows in found.items():
            self.assertEqual([r["status"] for r in rows], [CLI[key]["status"]], key)
            self.assertTrue(all(int(r["peak_mb"]) > 0 and float(r["cpu_s"]) >= 0 for r in rows), key)

    def attempted(self, key: tuple[str, str], rows: list[dict]) -> None:
        merge["attempted"](key, CLI[key], CLAIMS.get(key), rows, corpus)

    def test_an_attempt_that_says_something_else_is_rejected(self) -> None:
        found = merge["read_attempts"]()
        key = PLAIN
        (row,) = found[key]
        self.attempted(key, [row])
        for column, said in [("status", "refuted"), ("statement", "SourceStatementV11.Claim"), ("engine", "induction"),
                             ("ordinary", "not asked"), ("commit", "0" * 40), ("assisted", "symbolic.tsv"),
                             ("omitted", '[["fairness", 1]]'), ("wall_ms", "1")]:
            with self.subTest(column=column), self.assertRaises(SystemExit):
                self.attempted(key, [row | {column: said}])

    def test_no_attempt_two_of_one_route_and_two_conclusions_are_rejected(self) -> None:
        (row,) = merge["read_attempts"]()[PLAIN]
        earlier = row | dict(status="unverified", reason="resource timeout") | dict.fromkeys(
            ("statement", "assisted", "ordinary", "wall_ms", "cpu_s", "peak_mb", "host_mb"), "-")
        second = row | dict(attempt="2")
        for rows in ([], [row, row], [row, second], [second]):
            with self.subTest(rows=len(rows)), self.assertRaises(SystemExit):
                self.attempted(PLAIN, rows)
        # An earlier attempt that concluded nothing is kept beside the one that did.
        self.attempted(PLAIN, [earlier, second])
        for column, said in [("statement", "S"), ("assisted", "symbolic.tsv"), ("ordinary", "agrees"), ("host_mb", "1"),
                             ("commit", "0" * 40)]:
            with self.subTest(column=column), self.assertRaises(SystemExit):
                self.attempted(PLAIN, [earlier | {column: said}, second])
        # A proof by induction that says less than the result is kept beside it. One that says more, or that
        # refutes, is not.
        weaker = earlier | dict(status="verified-projected", statement="S", reason="-", engine="induction")
        self.attempted(PLAIN, [weaker, second])
        for status, result in [("verified-full", "verified-projected"), ("refuted", "verified-full")]:
            with self.subTest(status=status), self.assertRaises(SystemExit):
                merge["attempted"](PLAIN, CLI[PLAIN] | dict(status=result), None,
                                   [weaker | dict(status=status), second | dict(status=result, statement="-")],
                                   corpus)

    def test_projected_attempt_with_a_diagnostic_keeps_its_route_and_costs_after_a_later_failure(self) -> None:
        key, claim = next((k, c) for k, c in CLAIMS.items() if c["result"]["status"] == "verified-projected")
        result = claim["result"]
        step = dict(cpu_s=2.0)
        winner = dict(status=result["status"], statement=result["receipt"]["statement"],
                      route="proposed", proposal=step, replay=step, audit=step)
        failed = winner | dict(route="progress", status="unverified", statement="-", reason="resource limit",
                               replay=dict(cpu_s=17.0))
        for reason in ("-", "projected: properties@2 (induction did not prove a temporal property)"):
            run = dict(result=result, ordinary=claim["ordinary"], commit=claim["commit"], ms=5,
                       attempts=[winner | dict(reason=reason), failed])
            first, last = merge["attempts_of"](key, run, False, corpus)
            self.assertEqual((first["engine"], first["route"], first["reason"]), ("induction", "progress", "resource limit"))
            self.assertEqual((last["route"], last["replay_cpu_s"], last["reason"]), ("proposed", "2.0", "-"))

    def test_each_logged_attempt_is_a_row_and_only_the_last_has_the_costs_of_the_run(self) -> None:
        stage = dict(cpu_s=2.0, processes=1, peak_mb=9)
        log = dict(route="symbolic", status="unverified", reason="resource timeout", statement="-", proposal=stage,
                   replay=stage, audit=stage)
        claim = CLAIMS[PLAIN]
        run = dict(result=claim["result"], ordinary=claim["ordinary"], commit=claim["commit"], ms=5, cpu_s=3,
                   peak_mb=7, attempts=[log, log | dict(route="whole", status="verified-full", reason="-")])
        first, last = merge["attempts_of"](PLAIN, run, False, corpus)
        self.assertEqual([first[c] for c in ("engine", "route", "reason", "wall_ms", "proposal_cpu_s")],
                         ["induction", "symbolic", "resource timeout", "-", "2.0"])
        self.assertEqual([last[c] for c in ("engine", "route", "status", "wall_ms", "peak_mb")],
                         ["finite", "whole", claim["result"]["status"], "5", "7"])


class Logged(unittest.TestCase):
    """The line that `check.py` logs for an attempt by induction, read back from attempts.tsv. Lean is not run: the
    proposal and the proof are replaced by ones that end as they can."""

    def logged(self, check: dict, propose: Callable, prove: Callable) -> dict:
        check["attempt"].__globals__.update(propose=propose, prove=prove)
        with tempfile.TemporaryDirectory() as tmp:
            costs = Path(tmp) / "costs.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(costs)):
                result = check["attempt"](Path("lean"), Path(tmp), dict(graph={}, model="bag", limit=1, consent=False))
            claim = CLAIMS[PLAIN]
            run = dict(result=result, ordinary=claim["ordinary"], commit=claim["commit"], ms=5,
                       attempts=[json.loads(line) for line in costs.read_text().splitlines()])
            rows = merge["attempts_of"](PLAIN, run, False, corpus)
            with mock.patch.dict(merge["write_attempts"].__globals__, ATTEMPTS=Path(tmp) / "attempts.tsv"):
                merge["write_attempts"](rows)
                (found,) = merge["read_attempts"]().values()
        self.assertEqual(found, rows)
        (row,) = found
        return row

    def test_the_reasons_of_an_attempt_by_induction_are_read_back(self) -> None:
        check = runpy.run_path(str(HERE.parent / "cli/check.py"))
        # What a writer says is free text, and the end of it is kept as it is.
        said = 'no symbolic certificate: unsupported: "x"\tin Next\r\nand a second\rline'
        limit = "no symbolic certificate: the writer reached its limit of 600 CPU seconds"
        over = check["OVERSPENT"]
        # What is raised, whether the writer left a certificate before that, and the reason that is kept.
        for raised, certificate, reason in (
                (check["Refusal"](said), False, said),
                (check["Refusal"](limit), False, limit),
                (check["Refusal"]("Verify failed"), True, "no symbolic proof: Verify failed"),
                (check["Refusal"](over), True, f"no symbolic proof: {over}"),
                (subprocess.TimeoutExpired("lean", 1), True, "no symbolic proof: resource timeout")):
            with self.subTest(reason=reason):
                def propose(lean, lib, job: Path, inputs, budget=None) -> None:
                    (job / "plan.json").write_text(json.dumps(dict(route="symbolic")))
                    if certificate:
                        (job / "sym.json").write_text("{}")

                def prove(lean, lib, job: Path, inputs) -> None:
                    raise raised

                row = self.logged(check, propose, prove)
                self.assertEqual([row[c] for c in ("engine", "route", "status", "reason")],
                                 ["induction", "symbolic", "unverified", reason])


class Unlogged(unittest.TestCase):
    """A line of the log that cannot be read or written is reported, and changes no result."""

    PASS = dict(status="verified-full", engine="finite", semantics="v1.1", receipt=dict(statement="S"))
    REFUSED = dict(status="unverified", reason="Verify failed", scope=None)

    def test_a_log_that_fails_is_reported_and_changes_no_result(self) -> None:
        check = runpy.run_path(str(HERE.parent / "cli/check.py"))

        def inspect_job(lean, lib, job: Path, inputs) -> dict:
            return dict(self.PASS)

        for expected in (self.PASS, self.REFUSED):
            for fault in ("unwritable path", "corrupt plan.json"):
                def propose(lean, lib, job: Path, inputs, budget=None) -> None:
                    (job / "plan.json").write_text('{"rou' if fault == "corrupt plan.json" else '{"route": "whole"}')

                def prove(lean, lib, job: Path, inputs) -> None:
                    if expected is self.REFUSED:
                        raise check["Refusal"]("Verify failed")

                check["attempt"].__globals__.update(propose=propose, prove=prove, inspect_job=inspect_job)
                with self.subTest(status=expected["status"], fault=fault), tempfile.TemporaryDirectory() as tmp:
                    place = Path(tmp) / ("none/costs.jsonl" if fault == "unwritable path" else "costs.jsonl")
                    out, err = io.StringIO(), io.StringIO()
                    with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(place)), \
                            contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                        result = check["attempt"](Path("lean"), Path(tmp), dict(graph={}, model="bag", limit=1,
                                                                                consent=False))
                    self.assertEqual(result, expected)
                    self.assertEqual(out.getvalue(), "")
                    self.assertIn("attempt log", err.getvalue())


class Record(unittest.TestCase):
    def test_a_baseline_that_lacks_a_row_is_not_recorded(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(SystemExit, "no result for"):
                hosted["record"](Path(tmp))


if __name__ == "__main__":
    unittest.main()
