"""Exercise the raw last probe with synthetic answers for the continuation pairs."""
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


if __name__ == "__main__":
    unittest.main()
