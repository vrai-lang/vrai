"""Check the import controls with a child that can contradict its own JSON."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock

from ordinary import Comparison


class OrdinaryExit(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        home = Path(folder.name)
        self.binary = home / "spock"
        self.exercise = Mock(home=home, binary=self.binary)
        self.both = Comparison(self.exercise, "imports")

    def respond(self, kind: str, code: int, certificate_exit: int = 15) -> None:
        outcome = {"kind": kind}
        if kind == "error":
            outcome["message"] = "unknown member"
        self.binary.write_text(f"""#!/bin/sh
case "$*" in
    *--experimental-source-certificate*)
        echo '{{"result":{{"status":"unverified"}}}}'
        exit {certificate_exit} ;;
    *--json*)
        echo '{json.dumps(dict(outcome=outcome))}'
        exit {code} ;;
    *) exit 2 ;;
esac
""")
        self.binary.chmod(0o700)

    def compare(self, kind: str, code: int, expected: str) -> None:
        self.respond(kind, code)
        model = "fails" if expected == "invariant" else "holds"
        self.exercise.finite.return_value = {"status": "unverified"}
        self.both.expect("import", "main.spock", model, expected, "unverified")
        self.both.finish()

    def test_invariant_cannot_exit_zero(self) -> None:
        with self.assertRaises(AssertionError):
            self.compare("invariant", 0, "invariant")

    def test_ok_cannot_exit_one(self) -> None:
        with self.assertRaises(AssertionError):
            self.compare("ok", 1, "ok")

    def test_verdict_cannot_count_as_refusal(self) -> None:
        with self.assertRaises(AssertionError):
            self.compare("ok", 150, "refused")

    def test_matching_ordinary_exits_and_source_refusal(self) -> None:
        self.compare("ok", 0, "ok")
        self.compare("invariant", 1, "invariant")
        self.compare("error", 150, "refused")

    def late(self, code: int) -> None:
        self.respond("invariant", 1, certificate_exit=code)
        self.both.late("flag", {"lib": "const FLAG: Bool = true;"}, "use lib::*;", "FLAG")
        self.both.finish()

    def test_unverified_cannot_exit_zero(self) -> None:
        with self.assertRaises(AssertionError):
            self.late(0)

    def test_unverified_exits_fifteen(self) -> None:
        self.late(15)


if __name__ == "__main__":
    unittest.main()
