"""Exercise the raw last probe with synthetic continuation and step answers."""
from contextlib import redirect_stdout
from copy import deepcopy
import csv
from hashlib import sha256
from io import StringIO
import unittest

from candidate_checks import FAIR_REACH
import probe
from validate import ALL, CORPUS


def record(key: str, bad: bool) -> dict:
    entry, model = ALL[key][int(bad)]
    request = sha256(model.encode()).hexdigest()
    statement = "FairReachStatementV11.Claim"
    status = "refuted" if bad else "verified-full"
    proof = dict(property=dict(position=4, index=0), bound=deepcopy(FAIR_REACH[key]), strong=[False],
                 settings=[["fairness", 2], ["properties", 4]], holds=not bad)
    receipt = dict(request=request, statement=statement, fair_reach=deepcopy(proof))
    result = dict(semantics="v1.1", engine="induction", status=status, receipt=receipt, fair_reach=proof)
    stock = dict(spec=entry, model=model, outcome=dict(kind="ok"), unchecked=[], trace=[], expectation_matched=not bad)
    if bad:
        result.update(states=1, failure=dict(propertyFalse=proof["property"].copy()),
                      scope=dict(omitted=[], pending=[], constraints=[]))
        stock.update(outcome=dict(kind="property", name="State::" + model.removesuffix("_bad")),
                     trace=[dict(state=dict(n=0))])
    answer = dict(model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True, result=result)
    attempt = dict(model=model, request=request, statement=statement, status=status, reason="-",
                   route="fair_reach", audit=dict(processes=1), replay=dict(processes=1))
    return dict(entry=entry, model=model, lower=[None, None], attempts=[attempt],
                ordinary=[int(bad), stock, ""], experimental=[CORPUS["EXIT"][status], answer, ""])


class TargetBinding(unittest.TestCase):
    def setUp(self) -> None:
        with (probe.HERE / "pairs.tsv").open() as stream:
            self.rows = {row["id"]: row for row in csv.DictReader(stream, delimiter="\t")
                         if row["file"] == "continuation"}
        self.assertEqual(self.rows.keys(), FAIR_REACH.keys())
        self.assertEqual(len(self.rows), 2)

    def test_original_pairs(self) -> None:
        for key, row in self.rows.items():
            for bad in (False, True):
                with self.subTest(key=key, bad=bad), redirect_stdout(StringIO()):
                    data = record(key, bad)
                    original = deepcopy(data)
                    probe.check(row, data, bad)
                    self.assertEqual(data, original)

    def test_wrong_ordinary_trace(self) -> None:
        for key, row in self.rows.items():
            for bad, values in ((True, [False]), (True, [0.0]), (True, [1]), (True, []),
                                (True, [0, 1]), (False, [0])):
                with self.subTest(key=key, bad=bad, values=values), redirect_stdout(StringIO()):
                    data = record(key, bad)
                    data["ordinary"][1]["trace"] = [dict(state=dict(n=n)) for n in values]
                    with self.assertRaises(ValueError):
                        probe.check(row, data, bad)

    def test_unexpected_ordinary_loop(self) -> None:
        for key, row in self.rows.items():
            with self.subTest(key=key), redirect_stdout(StringIO()):
                data = record(key, True)
                data["ordinary"][1]["back_to"] = 0
                with self.assertRaises(ValueError):
                    probe.check(row, data, True)

    def test_consistent_but_wrong_target(self) -> None:
        for key, row in self.rows.items():
            other, = self.rows.keys() - {key}
            for bad in (False, True):
                for field, value in (("position", 3), ("index", 1), ("index", False),
                                     ("bound", FAIR_REACH[other]), ("holds", bad), ("holds", int(not bad))):
                    with self.subTest(key=key, bad=bad, field=field, value=value), redirect_stdout(StringIO()):
                        data = record(key, bad)
                        result = data["experimental"][1]["result"]
                        proof = result["fair_reach"]
                        if field in ("position", "index"):
                            proof["property"][field] = value
                            if field == "position":
                                proof["settings"][-1][1] = value
                            if bad:
                                result["failure"]["propertyFalse"][field] = value
                        else:
                            proof[field] = value
                        result["receipt"]["fair_reach"] = deepcopy(proof)
                        with self.assertRaises((AssertionError, ValueError)):
                            probe.check(row, data, bad)

    def test_one_copy_changed(self) -> None:
        for key, row in self.rows.items():
            for copy in ("failure", "result", "receipt"):
                with self.subTest(key=key, copy=copy), redirect_stdout(StringIO()):
                    data = record(key, True)
                    result = data["experimental"][1]["result"]
                    if copy == "failure":
                        result["failure"]["propertyFalse"]["index"] = False
                    else:
                        owner = result if copy == "result" else result["receipt"]
                        owner["fair_reach"]["holds"] = True
                    with self.assertRaises((AssertionError, ValueError)):
                        probe.check(row, data, True)


def step_record(key: str, bad: bool, back: int | None = None) -> dict:
    entry, model = ALL[key][int(bad)]
    request = sha256(model.encode()).hexdigest()
    status = "refuted" if bad else "verified-full"
    receipt = dict(request=request)
    result = dict(semantics="v1.1", engine="finite", status=status, receipt=receipt)
    stock = dict(spec=entry, model=model, outcome=dict(kind="ok"), unchecked=[], trace=[], expectation_matched=not bad)
    if bad:
        stock.update(outcome=dict(kind="step_property", name="State::" + model.removesuffix("_bad")),
                     trace=[dict(state=dict(n=n)) for n in (0, 2)])
        result.update(states=2, scope=dict(omitted=[], pending=[], constraints=[]))
    if key == "steps_to":
        receipt["statement"] = "StepStatementV11.Claim"
        result["step_properties"] = dict(position=2, names=["follows_toggle"])
        route = "edge" if bad else "proposed"
        if bad:
            result["failure"] = dict(stepPropertyFalse=dict(slot=0))
        else:
            result["engine"] = "induction"
            receipt["invariants"] = "proposed"
    else:
        receipt["statement"] = "BehaviorStatementV11.Claim"
        route = "lasso" if bad else "whole"
        prop = dict(position=2, index=0, open=False, standing="selected")
        result["behavior"] = dict(request=request, properties=[prop], fairness=[], requests=[], vacant=[], views=[])
        if bad:
            result["failure"] = dict(propertyFalse=dict(position=2, index=0))
            result["behavior"]["lasso"] = dict(states=[dict(n=0), dict(n=2)], back=back)
    answer = dict(model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True, result=result)
    attempt = dict(model=model, request=request, statement=receipt["statement"], status=status, reason="-",
                   route=route, audit=dict(processes=1), replay=dict(processes=1))
    return dict(entry=entry, model=model, lower=[None, None], attempts=[attempt],
                ordinary=[int(bad), stock, ""], experimental=[CORPUS["EXIT"][status], answer, ""])


class StepBinding(unittest.TestCase):
    def setUp(self) -> None:
        with (probe.HERE / "pairs.tsv").open() as stream:
            self.rows = {row["id"]: row for row in csv.DictReader(stream, delimiter="\t")}

    def test_step_pairs_preserve_raw_records(self) -> None:
        for key, bad, back in (("Temporal.Step", False, None), ("Temporal.Step", True, None),
                               ("Temporal.Step", True, 0), ("steps_to", False, None), ("steps_to", True, None)):
            with self.subTest(key=key, bad=bad, back=back), redirect_stdout(StringIO()):
                data = step_record(key, bad, back)
                original = deepcopy(data)
                probe.check(self.rows[key], data, bad)
                self.assertEqual(data, original)

    def rejected(self, data: dict, bad: bool = True) -> None:
        with redirect_stdout(StringIO()), self.assertRaises((AssertionError, ValueError)):
            probe.check(self.rows["Temporal.Step"], data, bad)

    def test_ordinary_prefix(self) -> None:
        for bad, values in ((True, [0]), (True, [False, 2]), (True, [0, 2.0]), (True, [0, 1]), (False, [0])):
            with self.subTest(bad=bad, values=values):
                data = step_record("Temporal.Step", bad)
                data["ordinary"][1]["trace"] = [dict(state=dict(n=n)) for n in values]
                self.rejected(data, bad)

    def test_ordinary_loop_even_when_lasso_returns(self) -> None:
        data = step_record("Temporal.Step", True, back=0)
        data["ordinary"][1]["back_to"] = 0
        self.rejected(data)

    def test_ordinary_duty(self) -> None:
        for field, value in (("kind", "property"), ("name", "State::follows_toggle")):
            with self.subTest(field=field):
                data = step_record("Temporal.Step", True)
                data["ordinary"][1]["outcome"][field] = value
                self.rejected(data)

    def test_checked_occurrence(self) -> None:
        for bad in (False, True):
            for field, value in (("position", 3), ("index", 1), ("index", False)):
                with self.subTest(bad=bad, field=field, value=value):
                    data = step_record("Temporal.Step", bad)
                    result = data["experimental"][1]["result"]
                    result["behavior"]["properties"][0][field] = value
                    if bad:
                        result["failure"]["propertyFalse"][field] = value
                    self.rejected(data, bad)

    def test_checked_lasso(self) -> None:
        for values, back in (([False, 2], None), ([0, 2.0], None), ([0, 1], None), ([0, 2], 1), ([0, 2], False)):
            with self.subTest(values=values, back=back):
                data = step_record("Temporal.Step", True, back)
                data["experimental"][1]["result"]["behavior"]["lasso"]["states"] = [dict(n=n) for n in values]
                self.rejected(data)

    def test_checked_route(self) -> None:
        for bad, route in ((False, "lasso"), (True, "whole")):
            with self.subTest(bad=bad, route=route):
                data = step_record("Temporal.Step", bad)
                data["attempts"][-1]["route"] = route
                self.rejected(data, bad)


if __name__ == "__main__":
    unittest.main()
