"""Controls for the reviewed obligation pin of the statement audit (#577)."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import statement_audit
from statement_audit import obligation_changes, read_obligations, stated_obligations

KEY = "⊢>Pipeline.Surface.ElabSafe∧1 Eq"
ROWS = [
    "E\tstatement\t⊢\t00000000000000a1\tT",
    f"E\tobligation\t{KEY}\t0000000012345678\tPipeline.Model.plain M = Bool.true",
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
        self.assertIn(f"moved {KEY} 0000000012345678 -> 0000000087654321", changes[0])

    def test_leaf_weakened_to_true_is_refused(self) -> None:
        weak = [ROWS[0], f"E\tobligation\t{KEY[:-3]} True\t0000000000000777\tTrue", ROWS[2]]
        changes = obligation_changes("c", stated_obligations("c", weak), self.reviewed)
        self.assertTrue(any(c.startswith("c: E new ⊢>Pipeline.Surface.ElabSafe∧1 True") for c in changes))
        self.assertTrue(any(c.startswith(f"c: E dropped {KEY}") for c in changes))

    def test_other_cases_are_not_compared(self) -> None:
        self.assertEqual(obligation_changes("d", {}, self.reviewed), [])

    def test_table_round_trip_and_duplicates(self) -> None:
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "obligations.tsv"
            row = f"c\tE\t{KEY}\t0000000012345678\tPipeline.Model.plain M = Bool.true"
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
        doctored = {**table, key: ("0" * 16, table[key][1])}
        with patch.object(statement_audit, "read_obligations", return_value=doctored):
            with self.assertRaises(SystemExit):
                statement_audit.check_obligation_table()


if __name__ == "__main__":
    unittest.main()
