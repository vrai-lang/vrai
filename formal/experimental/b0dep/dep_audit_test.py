"""Unit tests for the inventory, verdict and diff logic of dep_audit.py.
The Lean side is covered by `dep_audit.py controls`."""
import tempfile
import unittest
from pathlib import Path

import dep_audit as da

RAW = "\n".join([
    "toolchain\t4.37.0",
    "root\tC.contract\t00000000000000aa\tC",
    "statement\tC.contract\t∀ (M : Model), Good M",
    "import\tC.contract\tC",
    "import\tC.contract\tPipeline.Surface.Verify",
    "const\tC.contract\tC\ttheorem\t00000000000000aa\t00000000000000ff\tkernel",
    "const\tC.Good\tC\tdef\t00000000000000bb\t00000000000000ff\tkernel",
    "const\tC.impl\tC\tdef\t00000000000000cc\t00000000000000ff\tcompiled",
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
        r = da.Report.parse(RAW + "\nconst\tD.x\tD\tdef\t01\t00000000000000ff\tcompiled\nconst\tD.y\tD\tdef\t02\t00000000000000ff\tkernel")
        self.assertEqual(r.modules()["D"], "kernel")
        self.assertEqual(r.modules()["C"], "kernel")


class Verdicts(unittest.TestCase):
    def test_unused_forbidden_import_fails(self):
        f = da.failures(da.Report.parse(RAW), config())
        self.assertIn("forbidden import Pipeline.Surface.Verify of C.contract (import-only)", f)

    def test_forbidden_import_that_is_used_is_reported_once_as_forbidden(self):
        raw = RAW + "\nconst\tPipeline.Surface.Verify.x\tPipeline.Surface.Verify\tdef\t03\t00000000000000ff\tkernel"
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
        raw = RAW.replace("const\tC.impl\tC\tdef\t00000000000000cc\t00000000000000ff\tcompiled",
                          "const\tC.impl\tC\tdef\t00000000000000cc\t00000000000000ff\tkernel")
        self.assertIn("unsafe C.impl in the kernel closure", da.failures(da.Report.parse(raw), config()))

    def test_copy_fails_even_when_reviewed(self):
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.Tm\t0000000000000002")
        f = da.failures(da.Report.parse(RAW + "\ncandidate\tC.Good\t0000000000000001", legacy), config())
        self.assertIn("copy C.Good of legacy Pipeline.Surface.Tr.Tm", f)

    def test_a_reviewed_shared_match_passes_only_at_its_identity(self):
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.Tm\t0000000000000002")
        r = da.Report.parse(RAW + "\ncandidate\tC.Good\t0000000000000001", legacy)
        pinned = config(shared={("C.Good", "Pipeline.Surface.Tr.Tm"): "00000000000000ff"})
        self.assertFalse(any("copy" in l or "shared" in l for l in da.failures(r, pinned)))
        # The copy line stays in the inventory, so the reviewed inventory records it.
        self.assertIn("copy\tC.Good\tPipeline.Surface.Tr.Tm", r.inventory())
        edited = da.Report.parse(RAW.replace("bb\t00000000000000ff", "bb\t00000000000000fe")
                                 + "\ncandidate\tC.Good\t0000000000000001", legacy)
        f = da.failures(edited, pinned)
        self.assertIn("copy C.Good of legacy Pipeline.Surface.Tr.Tm", f)
        self.assertIn("stale shared C.Good of legacy Pipeline.Surface.Tr.Tm 00000000000000ff", f)

    def test_a_shared_pin_is_per_legacy_definition_and_fails_once_gone(self):
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.Other\t0000000000000002")
        r = da.Report.parse(RAW + "\ncandidate\tC.Good\t0000000000000001", legacy)
        pinned = config(shared={("C.Good", "Pipeline.Surface.Tr.Tm"): "00000000000000ff"})
        f = da.failures(r, pinned)
        self.assertIn("copy C.Good of legacy Pipeline.Surface.Tr.Other", f)
        self.assertIn("stale shared C.Good of legacy Pipeline.Surface.Tr.Tm 00000000000000ff", f)
        gone = da.failures(da.Report.parse(RAW), pinned)
        self.assertIn("stale shared C.Good of legacy Pipeline.Surface.Tr.Tm 00000000000000ff", gone)

    def test_only_candidates_match_legacy_fingerprints(self):
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.Tm\t0000000000000002")
        self.assertEqual(da.Report.parse(RAW, legacy).copies, set())

    def test_a_shared_legacy_fingerprint_keeps_every_legacy_name(self):
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.Z\t0000000000000002\n"
                                  "legacy\t00000000000000bb\tPipeline.Surface.Tr.A\t0000000000000002")
        both = ["Pipeline.Surface.Tr.A", "Pipeline.Surface.Tr.Z"]
        self.assertEqual(legacy, {"00000000000000bb": both, "alias:0000000000000002": both})

    def test_alias_match_adds_to_raw_matches_without_cross_matching_or_extending_pins(self):
        legacy = da.legacy_prints(
            "legacy\t00000000000000bb\tTr.Raw\t0000000000000002\n"
            "legacy\t00000000000000aa\tTr.Alias\t0000000000000001\n"
            "legacy\t0000000000000001\tTr.Unrelated\t00000000000000bb")
        r = da.Report.parse(RAW + "\ncandidate\tC.Good\t0000000000000001", legacy)
        self.assertEqual(r.copies, {("C.Good", "Tr.Raw"), ("C.Good", "Tr.Alias")})
        pinned = config(shared={("C.Good", "Tr.Raw"): "00000000000000ff"})
        self.assertEqual([f for f in da.failures(r, pinned) if "copy" in f],
                         ["copy C.Good of legacy Tr.Alias"])

    def test_rebuilt_exemptions_list_expanded_matches_without_counting_them_as_copies(self):
        legacy = da.legacy_prints("legacy\t00000000000000aa\tTr.Alias\t0000000000000001")
        r = da.Report.parse(RAW + "\nexempt\tderived\tC.Good\tC.Mode\t0000000000000001", legacy)
        self.assertEqual(r.copies, set())
        self.assertIn("exempt\tderived\tC.Good\tC.Mode\tTr.Alias", r.inventory())

    def test_missing_expanded_fingerprints_fail_closed(self):
        with self.assertRaises(da.AuditError):
            da.legacy_prints("legacy\t00000000000000bb\tTr.Raw")
        with self.assertRaises(da.AuditError):
            da.Report.parse(RAW + "\ncandidate\tC.Good")

    def test_a_pin_does_not_cover_a_further_legacy_definition_of_its_fingerprint(self):
        # The pin names Tr.A; a later legacy Tr.Z of the same shape is a copy of its own.
        legacy = da.legacy_prints("legacy\t00000000000000bb\tPipeline.Surface.Tr.A\t0000000000000002\n"
                                  "legacy\t00000000000000bb\tPipeline.Surface.Tr.Z\t0000000000000002")
        r = da.Report.parse(RAW + "\ncandidate\tC.Good\t0000000000000001", legacy)
        self.assertEqual(r.copies, {("C.Good", "Pipeline.Surface.Tr.A"), ("C.Good", "Pipeline.Surface.Tr.Z")})
        pinned = config(shared={("C.Good", "Pipeline.Surface.Tr.A"): "00000000000000ff"})
        self.assertEqual([l for l in da.failures(r, pinned) if "copy" in l or "shared" in l],
                         ["copy C.Good of legacy Pipeline.Surface.Tr.Z"])
        # Pinned under the greater name, the lesser one fails: no pin rides on sort order.
        pinned = config(shared={("C.Good", "Pipeline.Surface.Tr.Z"): "00000000000000ff"})
        self.assertEqual([l for l in da.failures(r, pinned) if "copy" in l or "shared" in l],
                         ["copy C.Good of legacy Pipeline.Surface.Tr.A"])

    def test_derived_exemptions_are_kept_in_the_inventory_with_their_legacy_matches(self):
        legacy = da.legacy_prints(
            "legacy\t00000000000000bb\tPipeline.Surface.Tr.Kind.ofNat\t0000000000000002")
        good = "\nexempt\tderived\tC.Good\tC.Mode\t0000000000000001"
        r = da.Report.parse(RAW + good + "\nexempt\tderived\tC.impl\tC.Mode\t0000000000000001", legacy)
        self.assertEqual(r.copies, set())
        self.assertFalse(any("copy" in l for l in da.failures(r, config())))
        inv = r.inventory()
        self.assertIn("exempt\tderived\tC.Good\tC.Mode\tPipeline.Surface.Tr.Kind.ofNat", inv)
        self.assertIn("exempt\tderived\tC.impl\tC.Mode\t-", inv)
        # A new exemption is a change against the reviewed inventory.
        more = da.Report.parse(RAW + good, legacy).inventory()
        self.assertEqual(da.diff(more, inv), ["+ exempt\tderived\tC.impl\tC.Mode\t-"])

    def test_an_exempt_line_needs_a_known_kind_and_four_fields(self):
        # DepAudit.lean prints these kinds; any other word, or a line that is
        # short or long, is refused rather than read as an exemption.
        self.assertEqual(da.EXEMPT_KINDS, ("derived", "sparseCasesOn", "sizeOf", "splitter", "matcher",
                                           "sameCtor", "construction"))
        for kind in da.EXEMPT_KINDS:
            r = da.Report.parse(RAW + f"\nexempt\t{kind}\tC.Good\tC.Mode\t0000000000000001")
            self.assertEqual(r.exempt["C.Good"], (kind, "C.Mode", "-"))
        for bad in ("exempt\tcopy\tC.Good\tC.Mode\t0000000000000001",
                    "exempt\tDerived\tC.Good\tC.Mode\t0000000000000001",
                    "exempt\tderived\tC.Good", "exempt\tderived\tC.Good\tC.Mode",
                    "exempt\tderived\tC.Good\tC.Mode\textra",
                    "exempt\tderived\tC.Good\tC.Mode\t0000000000000001\textra"):
            with self.assertRaises(da.AuditError, msg=bad) as e:
                da.Report.parse(RAW + "\n" + bad)
            self.assertIn("bad exempt line", str(e.exception))

    def test_every_compiled_module_under_each_legacy_prefix_is_found(self):
        with tempfile.TemporaryDirectory() as d:
            lib, own = Path(d) / "lib", Path(d) / "own"
            for f in [lib / "Pipeline/Surface/Verify.olean", lib / "Pipeline/Surface/Tr/Accept.olean",
                      own / "Pipeline/Surface/Tr/Base/Tm.olean", lib / "Pipeline/Model.olean"]:
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_bytes(b"")
            found = da.legacy_modules(f"{own}:{lib}", ["Pipeline.Surface.Tr", "Pipeline.Surface.Verify"])
        self.assertEqual(found, {"Pipeline.Surface.Tr": ["Pipeline.Surface.Tr.Accept",
                                                         "Pipeline.Surface.Tr.Base.Tm"],
                                 "Pipeline.Surface.Verify": ["Pipeline.Surface.Verify"]})

    def test_a_legacy_prefix_with_no_compiled_module_is_found_empty(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(da.legacy_modules(d, ["Pipeline.Surface.Verify"]),
                             {"Pipeline.Surface.Verify": []})

    def test_fingerprints_must_cover_every_legacy_module(self):
        text = ("legacymodule\tPipeline.Surface.Tr.Accept\n"
                "legacy\t0000000000000001\tPipeline.Surface.Tr.x\t0000000000000002")
        with self.assertRaises(da.AuditError):
            da.legacy_prints(text, ["Pipeline.Surface.Tr.Accept", "Pipeline.Surface.Verify"])
        self.assertEqual(da.legacy_prints(text, ["Pipeline.Surface.Tr.Accept"]),
                         {"0000000000000001": ["Pipeline.Surface.Tr.x"],
                          "alias:0000000000000002": ["Pipeline.Surface.Tr.x"]})

    def test_the_walk_never_imports_legacy_modules(self):
        c = config(imports=["C"], legacy=["Pipeline.Surface.Tr"])
        legacy = da.legacy_source(c, ["Pipeline.Surface.Tr.Accept"])
        self.assertNotIn("Pipeline.Surface.Tr.Accept", da.audit_source(c))
        self.assertIn("import Pipeline.Surface.Tr.Accept\n", legacy)
        self.assertNotIn("import C\n", legacy)


class Diffs(unittest.TestCase):
    def test_new_gone_and_changed_constants_are_named(self):
        old = da.Report.parse(RAW).inventory()
        new = da.Report.parse(RAW.replace("00000000000000bb", "00000000000000bd")
                              .replace("const\tC.impl\tC\tdef\t00000000000000cc\t00000000000000ff\tcompiled",
                                       "const\tC.copy\tC\tdef\t00000000000000ee\t00000000000000ff\tkernel")).inventory()
        d = da.diff(old, new)
        self.assertTrue(any(l.startswith("~ const\tC.Good") for l in d))
        self.assertTrue(any(l.startswith("+ const\tC.copy") for l in d))
        self.assertTrue(any(l.startswith("- const\tC.impl") for l in d))

    def test_a_body_pointed_at_an_identical_twin_is_a_change(self):
        old = da.Report.parse(RAW).inventory()
        new = da.Report.parse(RAW.replace("C.Good\tC\tdef\t00000000000000bb\t00000000000000ff",
                                          "C.Good\tC\tdef\t00000000000000bb\t00000000000000fe")).inventory()
        self.assertTrue(any(l.startswith("~ const\tC.Good") for l in da.diff(old, new)))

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


    def test_legacy_needs_its_reviewed_module_list(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "c.conf"
            p.write_text("forbid A\nroot X\nlegacy Pipeline.Surface.Tr\n")
            with self.assertRaises(da.AuditError):
                da.Config.parse(p)
            p.write_text("forbid A\nroot X\nlegacy Pipeline.Surface.Tr\nlegacy-list l.list\n")
            self.assertEqual(da.Config.parse(p).legacy_list, (Path(d) / "l.list").resolve())

    def test_shared_takes_name_legacy_and_identity_once(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "c.conf"
            p.write_text("forbid A\nroot X\nshared B.f Pipeline.Surface.Tr.g 00000000000000ff  # why\n")
            self.assertEqual(da.Config.parse(p).shared,
                             {("B.f", "Pipeline.Surface.Tr.g"): "00000000000000ff"})
            for bad in ("shared B.f Pipeline.Surface.Tr.g\n",
                        "shared B.f Pipeline.Surface.Tr.g 01\nshared B.f Pipeline.Surface.Tr.g 02\n"):
                p.write_text("forbid A\nroot X\n" + bad)
                with self.assertRaises(da.AuditError):
                    da.Config.parse(p)


class LegacyList(unittest.TestCase):
    def listed(self, text: str, prefixes: list[str]) -> list[str]:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "l.list"
            path.write_text(text)
            return da.read_legacy_list(config(legacy=prefixes, legacy_list=path))

    def test_the_list_is_read_sorted_without_comments(self):
        self.assertEqual(self.listed("# c\nPipeline.Surface.Verify\nPipeline.Surface.Tr.A  # x\n",
                                     ["Pipeline.Surface.Tr", "Pipeline.Surface.Verify"]),
                         ["Pipeline.Surface.Tr.A", "Pipeline.Surface.Verify"])

    def test_a_prefix_without_a_listed_module_is_refused(self):
        with self.assertRaises(da.AuditError):
            self.listed("Pipeline.Surface.Tr.A\n", ["Pipeline.Surface.Tr", "Pipeline.Surface.Verify"])

    def test_a_module_outside_the_prefixes_or_listed_twice_is_refused(self):
        with self.assertRaises(da.AuditError):
            self.listed("Pipeline.Surface.Tr.A\nPipeline.Model\n", ["Pipeline.Surface.Tr"])
        with self.assertRaises(da.AuditError):
            self.listed("Pipeline.Surface.Tr.A\nPipeline.Surface.Tr.A\n", ["Pipeline.Surface.Tr"])


if __name__ == "__main__":
    unittest.main()
