"""Unit tests for the inventory, verdict and diff logic of dep_audit.py.
The Lean side is covered by `dep_audit.py controls`."""
import unittest

import dep_audit as da

RAW = "\n".join([
    "toolchain\t4.37.0",
    "root\tC.contract\t00000000000000aa\tC",
    "statement\tC.contract\t∀ (M : Model), Good M",
    "import\tC.contract\tC",
    "import\tC.contract\tPipeline.Surface.Verify",
    "const\tC.contract\tC\ttheorem\t00000000000000aa\tkernel",
    "const\tC.Good\tC\tdef\t00000000000000bb\tkernel",
    "const\tC.impl\tC\tdef\t00000000000000cc\tcompiled",
    "trust\tC.impl\tunsafe",
    "axiom\tpropext",
])


def config(**kw) -> da.Config:
    c = da.Config(roots=["C.contract"], forbid=["Pipeline.Surface.Tr", "Pipeline.Surface.Verify"],
                  axioms=list(da.DEFAULT_AXIOMS))
    for k, v in kw.items():
        setattr(c, k, v)
    return c


class Inventory(unittest.TestCase):
    def test_statement_is_pinned_by_sha256_of_its_print(self):
        r = da.Report.parse(RAW)
        fp, sha, module = r.roots["C.contract"]
        self.assertEqual((fp, module), ("00000000000000aa", "C"))
        self.assertEqual(len(sha), 64)
        weakened = da.Report.parse(RAW.replace("Good M", "Good M ∨ True"))
        self.assertNotEqual(weakened.roots["C.contract"][1], sha)

    def test_inventory_is_sorted_and_round_trips_through_diff(self):
        lines = da.Report.parse(RAW).inventory()
        self.assertEqual(da.diff(lines, lines), [])
        consts = [l for l in lines if l.startswith("const\t")]
        self.assertEqual(consts, sorted(consts))

    def test_module_via_kernel_wins_over_compiled(self):
        r = da.Report.parse(RAW + "\nconst\tD.x\tD\tdef\t01\tcompiled\nconst\tD.y\tD\tdef\t02\tkernel")
        self.assertEqual(r.modules()["D"], "kernel")
        self.assertEqual(r.modules()["C"], "kernel")


class Verdicts(unittest.TestCase):
    def test_unused_forbidden_import_fails(self):
        f = da.failures(da.Report.parse(RAW), config())
        self.assertIn("forbidden import Pipeline.Surface.Verify of C.contract (import-only)", f)

    def test_forbidden_import_that_is_used_is_reported_once_as_forbidden(self):
        raw = RAW + "\nconst\tPipeline.Surface.Verify.x\tPipeline.Surface.Verify\tdef\t03\tkernel"
        raw += "\nforbidden\tPipeline.Surface.Verify.x\tPipeline.Surface.Verify\tkernel\tC.contract -> x"
        f = da.failures(da.Report.parse(raw), config())
        self.assertFalse(any("import-only" in l for l in f))
        self.assertTrue(any(l.startswith("forbidden Pipeline.Surface.Verify.x") for l in f))

    def test_prefix_is_by_component(self):
        self.assertTrue(da.under("Pipeline.Surface.Tr.Accept", ["Pipeline.Surface.Tr"]))
        self.assertFalse(da.under("Pipeline.Surface.TrX", ["Pipeline.Surface.Tr"]))

    def test_disallowed_axiom_and_sorry_fail(self):
        f = da.failures(da.Report.parse(RAW + "\naxiom\tsorryAx"), config())
        self.assertIn("axiom sorryAx is not allowed", f)
        self.assertNotIn("axiom propext is not allowed", f)

    def test_unsafe_fails_only_in_the_kernel_closure(self):
        f = da.failures(da.Report.parse(RAW), config())
        self.assertFalse(any("unsafe" in l for l in f))
        raw = RAW.replace("const\tC.impl\tC\tdef\t00000000000000cc\tcompiled",
                          "const\tC.impl\tC\tdef\t00000000000000cc\tkernel")
        self.assertIn("unsafe C.impl in the kernel closure", da.failures(da.Report.parse(raw), config()))

    def test_copy_fails_even_when_reviewed(self):
        f = da.failures(da.Report.parse(RAW + "\ncopy\tC.Tm\tPipeline.Surface.Tr.Tm"), config())
        self.assertIn("copy C.Tm of legacy Pipeline.Surface.Tr.Tm", f)


class Diffs(unittest.TestCase):
    def test_new_gone_and_changed_constants_are_named(self):
        old = da.Report.parse(RAW).inventory()
        new = da.Report.parse(RAW.replace("00000000000000bb", "00000000000000bd")
                              .replace("const\tC.impl\tC\tdef\t00000000000000cc\tcompiled",
                                       "const\tC.copy\tC\tdef\t00000000000000ee\tkernel")).inventory()
        d = da.diff(old, new)
        self.assertTrue(any(l.startswith("~ const\tC.Good") for l in d))
        self.assertTrue(any(l.startswith("+ const\tC.copy") for l in d))
        self.assertTrue(any(l.startswith("- const\tC.impl") for l in d))

    def test_header_comments_are_not_compared(self):
        lines = da.Report.parse(RAW).inventory()
        self.assertEqual(da.diff(["# old header", *lines[3:]], lines), [])


class ConfigParsing(unittest.TestCase):
    def test_unknown_directive_and_missing_root_are_refused(self):
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "c.conf"
            p.write_text("forbid A\nroot X\nbogus Y\n")
            with self.assertRaises(da.AuditError):
                da.Config.parse(p)
            p.write_text("forbid A\n")
            with self.assertRaises(da.AuditError):
                da.Config.parse(p)
            p.write_text("forbid A\nroot X  # comment\ninventory inv.txt\n")
            c = da.Config.parse(p)
            self.assertEqual((c.roots, c.axioms, c.inventory), (["X"], list(da.DEFAULT_AXIOMS),
                                                                (Path(d) / "inv.txt").resolve()))


if __name__ == "__main__":
    unittest.main()
