"""End-to-end controls with the actual engine, parser, kernel and fresh proof audit."""
from copy import deepcopy
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from driver import BIN, FLAGS, ROOT, Checker, Result, agree, cli, decode, encode, observe, request

SOURCE = "ci/language_pairs/last/assumptions.spock"
BAD = "admitted_bad"
ENTRY = "assumptions.spock"


def variant(root: Path, names: str, *, limit: int = 0, before: str = "", extra: str = "") -> None:
    # The child only overrides N. The parent supplies the setting (and position).
    text = (ROOT / SOURCE).read_text().replace("const N: Int;", """use threshold;
const N: Int;
fn yes() -> Bool { true }
fn fault() -> Bool { 1 / N == 1 }
fn huge() -> Bool { (0..55).subsets().len() > 0 }""")
    text = text.replace("N > 0", "N > threshold::LIMIT").replace("State { n: N }", "State { n: 1 / N }")
    text = text.replace("impl State {", """impl State {
    fn small(self) -> Bool { self.n < 2 }
    fn edge(self, other: State) -> Bool { self.n <= other.n }""")
    text = text.replace("    assumptions = [positive];", f"    {before}assumptions = [{names}]; {extra}")
    root.mkdir()
    (root / ENTRY).write_text(text + "\nmodel another { ..admitted_ok; const N = 0; }\n")
    (root / "threshold.spock").write_text(f"const LIMIT: Int = {limit};\n")


def ordinary(root: Path, entry: str, model: str) -> tuple[int, dict]:
    proc = subprocess.run([BIN, "check", entry, "--model", model, "--json", "--no-cache"],
                          cwd=root, stdout=subprocess.PIPE, timeout=120)
    print(model, proc.returncode, proc.stdout.decode(), flush=True)
    return proc.returncode, decode(proc.stdout)


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.checker = Checker(cls.root)
        cls.bad = cls.checker.run(ROOT, SOURCE, BAD)
        cls.cases = {}
        for key, names, options in [
            ("early", "positive, fault", {}),
            ("fault", "fault, positive", {}),
            ("repeat", "yes, positive, positive", {}),
            ("import", "yes, positive, positive", dict(limit=1)),
            ("shift", "yes, positive, positive", dict(before="deadlock = true; ")),
            ("state", "positive", dict(extra="constraints = [State::small];")),
            ("step", "positive", dict(extra="step_constraints = [State::edge];")),
            ("expect", "positive", dict(extra="expect = assumption;")),
            ("property", "positive", dict(extra="step_properties = [State::edge];")),
        ]:
            home = cls.root / key
            variant(home, names, **options)
            cls.cases[key] = cls.checker.run(home, ENTRY, BAD)
        cls.cases["model"] = cls.checker.run(cls.root / "repeat", ENTRY, "another")

    def accepted(self, result: Result, index: int, names: list[str], position: int) -> dict:
        self.assertEqual((result.code, result.raw["result"]["status"]), (15, "unverified"))
        self.assertNotIn("receipt", result.raw["result"])
        packet = result.receipt
        self.assertIsNotNone(packet)
        self.assertEqual(packet["request"], request(result.observed))
        self.assertEqual((packet["position"], packet["index"], packet["name"]), (position, index, "positive"))
        self.assertEqual([(a["position"], a["index"], a["name"]) for a in packet["assumptions"]],
                         [(position, i, n) for i, n in enumerate(names)])
        result.verify(decode(encode(packet)))
        print("accepted", encode(packet).decode(), flush=True)
        return packet

    def test_inherited_pair_and_stateless_baseline(self):
        for model, code, status, statement in [
            ("admitted_ok", 0, "verified-full", "SourceStatementV11.Claim"),
            ("alone_bad", 1, "assumptions-refuted", "AssumeStatementV11.Claim"),
        ]:
            result = self.checker.run(ROOT, SOURCE, model)
            self.assertIsNone(result.receipt)
            self.assertEqual((result.code, result.raw["result"]["status"]), (code, status))
            self.assertEqual(result.raw["result"]["receipt"]["statement"], statement)
            ordinary_code, report = ordinary(ROOT, SOURCE, model)
            self.assertEqual(ordinary_code, code)
            if code == 0:
                self.assertEqual(report["distinct"], 2)
                self.assertEqual(report["outcome"], {"kind": "ok"})
            else:
                self.assertEqual(report["outcome"], {"kind": "assumption", "name": "positive"})
                self.assertEqual(result.raw["result"]["failure"], {"false": 0})
                with self.assertRaises(ValueError):
                    self.bad.verify(result.raw["result"]["receipt"])
        self.accepted(self.bad, 0, ["positive"], 1)
        code, report = ordinary(ROOT, SOURCE, BAD)
        self.assertEqual(code, 1)
        self.assertEqual(report["outcome"], {"kind": "assumption", "name": "positive"})
        self.assertEqual(report["distinct"], 0)

    def test_order_and_short_circuit(self):
        # Linking places the binding of threshold::LIMIT before the parent's N.
        self.accepted(self.cases["early"], 0, ["positive", "fault"], 2)
        fault = self.cases["fault"]
        self.assertIsNone(fault.receipt)
        self.assertIsNone(fault.observed["failure"])
        self.assertIn("assumption 0 faults", fault.raw["result"]["reason"])
        with TemporaryDirectory(dir=self.root) as work:
            self.assertFalse(self.checker.prove(Path(work), fault.observed))
        packet = self.accepted(self.cases["repeat"], 1, ["yes", "positive", "positive"], 2)
        self.assertEqual(packet["assumptions"][1]["function"], packet["assumptions"][2]["function"])
        with self.assertRaises(ValueError):
            self.cases["repeat"].verify(dict(packet, index=2))

    def test_constraints_and_omissions(self):
        for key in ("state", "step", "expect", "property"):
            with self.subTest(case=key):
                case = self.cases[key]
                self.assertEqual(case.observed["failure"], "positive")
                self.assertIsNone(case.receipt)
                with TemporaryDirectory(dir=self.root) as job:
                    self.assertFalse(self.checker.prove(Path(job), case.observed))

    def test_expect_grading_unchanged(self):
        home = self.root / "expect"
        code, report = ordinary(home, ENTRY, BAD)
        self.assertEqual(code, 0)
        self.assertTrue(report["expectation_matched"])
        graded = subprocess.run([BIN, "check", ENTRY, "--model", BAD, *FLAGS, "--experimental-expectation-grade"],
                                cwd=home, stdout=subprocess.PIPE, timeout=2400)
        self.assertEqual(graded.returncode, 15)
        self.assertEqual(decode(graded.stdout), self.cases["expect"].raw)
        self.assertNotIn("test_grade", self.cases["expect"].raw)

    def test_gap_before_false(self):
        home = self.root / "gap"
        variant(home, "yes, huge, positive")
        obs = observe(home, ENTRY, BAD)
        self.assertIsNone(obs["failure"])
        with TemporaryDirectory(dir=self.root) as job:
            self.assertFalse(self.checker.prove(Path(job), obs))

    def test_failed_admission(self):
        home = self.root / "invalid"
        variant(home, "missing, positive")
        with self.assertRaises(subprocess.CalledProcessError):
            observe(home, ENTRY, BAD)

    def test_no_result_on_exhausted_proof_budget(self):
        with TemporaryDirectory(dir=self.root) as job:
            place = Path(job)
            previous = os.environ.get("SPOCK_SOURCE_TIMEOUT_MS")
            try:
                os.environ["SPOCK_SOURCE_TIMEOUT_MS"] = "1"
                with self.assertRaises(subprocess.TimeoutExpired):
                    self.checker.prove(place, self.bad.observed)
            finally:
                if previous is None:
                    os.environ.pop("SPOCK_SOURCE_TIMEOUT_MS")
                else:
                    os.environ["SPOCK_SOURCE_TIMEOUT_MS"] = previous
            self.assertFalse((place / "audited.json").exists())

    def test_swapped_and_tampered(self):
        case = self.cases["repeat"]
        packet = case.receipt
        for key in ("early", "model", "import", "shift"):
            other = self.cases[key]
            self.assertIsNotNone(other.receipt)
            self.assertNotEqual(packet["request"], other.receipt["request"])
            with self.assertRaises(ValueError):
                other.verify(packet)
        for edits in (dict(index=True), dict(model="another"), dict(position=0), dict(name="yes"),
                      dict(request="0" * 64), dict(grade=True), dict(assumptions=packet["assumptions"][1:])):
            with self.assertRaises(ValueError):
                case.verify(dict(packet, **edits))
        for field, value in (("name", "positive"), ("index", 2), ("function", -1)):
            changed = deepcopy(packet)
            changed["assumptions"][0][field] = value
            with self.assertRaises(ValueError):
                case.verify(changed)

    def test_stale_position_even_after_refreshing_digest(self):
        shifted = self.cases["shift"]
        packet = self.accepted(shifted, 1, ["yes", "positive", "positive"], 3)
        stale = dict(self.cases["repeat"].receipt, request=packet["request"])
        with self.assertRaises(ValueError):
            shifted.verify(stale)

    def test_shift_in_original_parent_without_imports(self):
        home = self.root / "original_shift"
        path = home / SOURCE
        path.parent.mkdir(parents=True)
        setting = "    assumptions = [positive];"
        path.write_text((ROOT / SOURCE).read_text().replace(setting, "    deadlock = true;\n" + setting))
        shifted = self.checker.run(home, SOURCE, BAD)
        packet = self.accepted(shifted, 0, ["positive"], 2)
        with self.assertRaises(ValueError):
            shifted.verify(self.bad.receipt)
        with self.assertRaises(ValueError):
            shifted.verify(dict(self.bad.receipt, request=packet["request"]))

    def test_disagreement_and_bare_exit_never_suffice(self):
        case = self.cases["repeat"]
        for change in (dict(failure=None), dict(failure="yes"), dict(names=["positive"] * 3)):
            with self.assertRaises(ValueError):
                agree(case.observed | change, case.raw, case.code, case.attempts, case.receipt)
        with self.assertRaises(ValueError):
            agree(case.observed, case.raw, case.code, [], case.receipt)
        with self.assertRaisesRegex(ValueError, "budget exhausted"):
            agree(case.observed, case.raw, case.code,
                  [dict(case.attempts[0], reason="resource timeout"), *case.attempts], case.receipt)
        with self.assertRaises(ValueError):
            case.verify(case.raw["result"])
        with self.assertRaises(ValueError):
            self.cases["fault"].verify(case.receipt)

    def test_imported_proof_cannot_change_graph_or_model(self):
        for other in ("model", "import", "shift"):
            with self.subTest(other=other), TemporaryDirectory(dir=self.root) as tmp:
                job = Path(tmp)
                self.assertTrue(self.checker.prove(job, self.cases["repeat"].observed))
                with self.assertRaisesRegex(cli.Refusal, "StatefulAudit failed"):
                    self.checker.audit(job, self.cases[other].observed)
                self.assertIn("type mismatch", (job / "StatefulAudit.log").read_text().lower())
                self.assertFalse((job / "audited.json").exists())


if __name__ == "__main__":
    print("optimization", sys.flags.optimize, flush=True)
    unittest.main(verbosity=2)
