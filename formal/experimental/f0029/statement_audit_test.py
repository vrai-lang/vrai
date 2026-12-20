"""Controls for the reviewed obligation pin of the statement audit (#577)."""

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import unittest.mock
from unittest.mock import patch

import statement_audit
from statement_audit import obligation_changes, read_obligations, stated_obligations

KEY = "⊢>Pipeline.Surface.ElabSafe∧1 Eq"
DIGEST = "0000000012345678.00000000000000c3"
FULL = "@Eq.{1} Bool (Pipeline.Model.plain M) Bool.true"
ROWS = [
    "E\tstatement\t⊢\t00000000000000a1\tT",
    f"E\tobligation\t{KEY}\t{DIGEST}\tPipeline.Model.plain M = Bool.true\t{FULL}",
    "E\tconditional\t⊢>Pipeline.Surface.ElabSafe Or\t00000000000000b2\tP ∨ Q",
]


class ObligationPin(unittest.TestCase):
    def setUp(self) -> None:
        self.reviewed = stated_obligations("c", ROWS)

    def test_reviewed_inventory_passes(self) -> None:
        self.assertEqual(obligation_changes("c", stated_obligations("c", ROWS), self.reviewed), [])

    def test_same_key_moved_digest_is_refused(self) -> None:
        doctored = [ROWS[0], ROWS[1].replace("0000000012345678", "0000000087654321"), ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", doctored), self.reviewed)
        self.assertEqual(len(changes), 1)
        self.assertIn(f"moved {KEY} {DIGEST} -> 0000000087654321.", changes[0])

    def test_mentioned_definition_change_is_refused(self) -> None:
        """Same term, same print: only a definition the leaf mentions changed."""
        doctored = [ROWS[0], ROWS[1].replace(".00000000000000c3", ".00000000000000c4"), ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", doctored), self.reviewed)
        self.assertEqual(len(changes), 1)
        self.assertIn(f"moved {KEY} {DIGEST} -> 0000000012345678.00000000000000c4", changes[0])

    def test_whole_print_change_is_refused(self) -> None:
        """A colliding 32-bit hash still prints differently."""
        doctored = [ROWS[0], ROWS[1].replace(FULL, FULL.replace("Bool.true", "Bool.false")), ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", doctored), self.reviewed)
        self.assertEqual(len(changes), 1)
        self.assertIn(f"reprinted {KEY}", changes[0])

    def test_elided_print_change_is_refused(self) -> None:
        doctored = [ROWS[0], ROWS[1].replace("M = Bool.true", "M = Bool.false"), ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", doctored), self.reviewed)
        self.assertEqual(len(changes), 1)
        self.assertIn(f"reprinted {KEY}", changes[0])

    def test_row_without_whole_print_is_refused(self) -> None:
        with self.assertRaises(SystemExit):
            stated_obligations("c", [ROWS[1].rsplit("\t", 1)[0]])

    def test_leaf_weakened_to_true_is_refused(self) -> None:
        weak = [ROWS[0], f"E\tobligation\t{KEY[:-3]} True\t0000000000000777.0000000000000001\tTrue\tTrue",
                ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", weak), self.reviewed)
        self.assertTrue(any(c.startswith("c: E new ⊢>Pipeline.Surface.ElabSafe∧1 True") for c in changes))
        self.assertTrue(any(c.startswith(f"c: E dropped {KEY}") for c in changes))

    def test_other_cases_are_not_compared(self) -> None:
        self.assertEqual(obligation_changes("d", {}, self.reviewed), [])

    def test_table_round_trip_and_duplicates(self) -> None:
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "obligations.tsv"
            sha = hashlib.sha256(FULL.encode()).hexdigest()
            row = f"c\tE\t{KEY}\t{DIGEST}\t{sha}\tPipeline.Model.plain M = Bool.true"
            path.write_text(f"# header\n{row}\n")
            self.assertEqual(read_obligations(path), self.reviewed)
            path.write_text(f"{row}\n{row}\n")
            with self.assertRaises(SystemExit):
                read_obligations(path)

    def test_committed_ledger_matches_the_table(self) -> None:
        statement_audit.check_obligation_table()

    def test_ledger_differing_from_the_table_is_refused(self) -> None:
        table = read_obligations()
        key = next(iter(table))
        doctored = {**table, key: ("0" * 16, *table[key][1:])}
        with patch.object(statement_audit, "read_obligations", return_value=doctored):
            with self.assertRaises(SystemExit):
                statement_audit.check_obligation_table()

    def test_strict_run_differing_from_the_table_is_refused(self) -> None:
        """check_stated compares the run itself, not the regenerated ledger."""
        table = {("c", "E", KEY): stated_obligations("c", ROWS)[("c", "E", KEY)]}
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            with patch.object(statement_audit, "read_obligations", return_value=table):
                (work / "inventory.txt").write_text("\n".join(ROWS) + "\n")
                statement_audit.check_stated({"c": work})
                (work / "inventory.txt").write_text(
                    "\n".join([ROWS[0], ROWS[1].replace("M = Bool.true", "M = Bool.false")]) + "\n")
                with self.assertRaises(SystemExit):
                    statement_audit.check_stated({"c": work})


class InstalledManifest(unittest.TestCase):
    def install(self, root: Path) -> None:
        (root / "modules").mkdir()
        (root / "modules" / "SemCheck.olean").write_bytes(b"checked")
        (root / "RustSearchVerify.lean").write_text("theorem t : True := trivial\n")
        hashes = {str(f.relative_to(root)): hashlib.sha256(f.read_bytes()).hexdigest()
                  for f in root.rglob("*") if f.is_file()}
        hashes["/host/bin/lean"] = "0" * 64
        (root / "manifest.json").write_text(json.dumps({"hashes": hashes}))

    def test_recorded_installation_passes(self) -> None:
        with TemporaryDirectory() as tmp:
            self.install(Path(tmp))
            statement_audit.check_manifest(Path(tmp))

    def test_rebuilt_module_is_refused(self) -> None:
        with TemporaryDirectory() as tmp:
            self.install(Path(tmp))
            (Path(tmp) / "modules" / "SemCheck.olean").write_bytes(b"weakened")
            with self.assertRaises(SystemExit):
                statement_audit.check_manifest(Path(tmp))

    def test_unlisted_module_is_refused(self) -> None:
        with TemporaryDirectory() as tmp:
            self.install(Path(tmp))
            (Path(tmp) / "modules" / "Extra.olean").write_bytes(b"extra")
            with self.assertRaises(SystemExit):
                statement_audit.check_manifest(Path(tmp))


class StrictModes(unittest.TestCase):
    """Every strict mode compares its run with the reviewed table."""

    def drive(self, argv: list[str]) -> tuple[unittest.mock.MagicMock, dict[str, Path]]:
        with TemporaryDirectory() as tmp:
            work = Path(tmp) / "work"
            work.mkdir()
            (work / "inventory.txt").write_text("")
            stubs = {name: unittest.mock.MagicMock(return_value=work) for name in [
                "require", "build_audit", "run_case", "installed_case", "external_case",
                "check_manifest", "check_runtime_names", "check_obligation_table",
                "check_policies", "check_coverage", "check_stated", "mutation_controls"]}
            args = [a.replace("OUT", str(Path(tmp) / "out")) for a in argv]
            with patch.multiple(statement_audit, **stubs), patch("sys.argv", ["audit", *args]), \
                    redirect_stdout(io.StringIO()):
                statement_audit.main()
            return stubs["check_stated"], stubs

    def assert_compared(self, argv: list[str]) -> None:
        check_stated, stubs = self.drive(argv)
        check_stated.assert_called_once()
        works = check_stated.call_args.args[0]
        self.assertTrue(works, f"{argv[0]}: compared no case")
        stubs["check_obligation_table"].assert_called_once()
        stubs["check_policies"].assert_called_once_with(works)

    def test_fixture_mode_compares(self) -> None:
        self.assert_compared(["lane_lean.py", "modules", "dump", "OUT"])

    def test_installed_mode_compares(self) -> None:
        self.assert_compared(["--installed", "lane_lean.py", "inst", "runs", "OUT"])

    def test_external_mode_compares(self) -> None:
        self.assert_compared(["--external", "lane_lean.py", "m82", "root", "si05", "OUT"])

    def test_inventory_mode_does_not_compare(self) -> None:
        check_stated, _ = self.drive(["--inventory", "lane_lean.py", "modules", "dump", "OUT"])
        check_stated.assert_not_called()


if __name__ == "__main__":
    unittest.main()
