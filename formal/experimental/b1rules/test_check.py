"""The check refuses each way in which it could pass and prove less.

Needs LEAN, the path of the pinned Lean. The modules here are small and do not need the library.
"""

from __future__ import annotations

import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import check
import library

LEAN = Path(os.environ["LEAN"])
GOOD = "theorem ok : True := trivial\n"


class CheckTest(unittest.TestCase):
    def setUp(self) -> None:
        folder = TemporaryDirectory(prefix="b1rules-test-")
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def check(self, source: str, *theorems: str) -> None:
        (self.work / "M.lean").write_text(source, encoding="utf-8")
        check.check_modules(LEAN, {"M": list(theorems)}, self.work, str(self.work))

    def refuses(self, reason: str, source: str, *theorems: str) -> None:
        with self.assertRaisesRegex(ValueError, reason):
            self.check(source, *theorems)

    def test_accepts_the_listed_theorems(self) -> None:
        self.check(
            GOOD + "private theorem own (p : Prop) : p ∨ ¬p := Classical.em p\n",
            "ok",
            "own",
        )

    def test_refuses_a_dropped_theorem(self) -> None:
        self.refuses(r"missing \['gone'\]", GOOD, "ok", "gone")

    def test_refuses_a_theorem_that_became_a_definition(self) -> None:
        self.refuses(r"missing \['ok'\]", "def ok : Nat := 0\n", "ok")

    def test_refuses_a_theorem_that_is_not_listed(self) -> None:
        self.refuses(r"not listed \['ok'\]", GOOD)

    def test_refuses_an_axiom_that_no_listed_theorem_uses(self) -> None:
        self.refuses("unexpected axiom cheat", "axiom cheat : False\n" + GOOD, "ok")

    def test_refuses_an_anonymous_claim(self) -> None:
        self.refuses(
            "an example is not audited", GOOD + "example : True := trivial\n", "ok"
        )

    def test_refuses_sorry_when_warnings_are_not_errors(self) -> None:
        source = "set_option warningAsError false\ntheorem t : False := by sorry\n"
        self.refuses("unexpected output", source, "t")

    def test_refuses_sorry_without_a_warning(self) -> None:
        source = "set_option warn.sorry false\ntheorem t : False := by sorry\n"
        self.refuses("unexpected axiom sorryAx", source, "t")

    def test_refuses_a_proof_that_skipped_the_kernel(self) -> None:
        source = """import Lean
open Lean
set_option debug.skipKernelTC true in
run_elab addDecl (.thmDecl
  { name := `t, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
"""
        self.refuses("leanchecker|M failed", source, "t")

    def test_refuses_a_module_that_is_not_listed_or_not_there(self) -> None:
        (self.work / "A.lean").write_text(GOOD, encoding="utf-8")
        check.check_list(self.work, {"A"}, {"Other"})
        for names in (set[str](), {"A", "B"}):
            with self.assertRaisesRegex(ValueError, "not listed or not there"):
                check.check_list(self.work, names, set())

    def test_refuses_a_module_with_a_name_of_the_library(self) -> None:
        (self.work / "A.lean").write_text(GOOD, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "names of the pinned library"):
            check.check_list(self.work, {"A"}, {"A"})

    def test_refuses_a_toolchain_with_another_shared_library(self) -> None:
        library.compiler(LEAN)
        shared = self.work / "lib/lean/libleanshared.so"
        for file in (self.work / "bin/lean", shared):
            file.parent.mkdir(parents=True)
            file.write_bytes(b"stock")
        stock = library.toolchain(self.work)
        shared.write_bytes(b"other")
        self.assertNotEqual(stock, library.toolchain(self.work))
        with self.assertRaisesRegex(ValueError, "unknown toolchain"):
            library.compiler(self.work / "bin/lean")


if __name__ == "__main__":
    unittest.main()
