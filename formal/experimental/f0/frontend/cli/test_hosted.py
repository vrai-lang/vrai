"""Which jobs a hosted run of the CLI's controls has. `just hosted-test`."""
import unittest

import hosted


class Plan(unittest.TestCase):
    def test_without_items_the_run_has_every_check_of_an_induction(self) -> None:
        found = hosted.plan("cli")
        self.assertEqual(found["ranks"], ["controls", "prove"])
        self.assertEqual((*found["groups"], *hosted.RANK), hosted.DEFAULT)
        self.assertLessEqual(set(found["groups"]), hosted.groups())

    def test_only_what_is_asked_for_runs_and_once(self) -> None:
        self.assertEqual(hosted.plan("cli maps rank_prove maps"), dict(groups=["maps"], ranks=["prove"]))

    def test_what_is_no_group_is_refused(self) -> None:
        for run in ("", "maps", "cli nothing", "cli run", "cli job", "cli $(true)", "cli maps;true"):
            with self.subTest(run=run), self.assertRaises(SystemExit):
                hosted.plan(run)


if __name__ == "__main__":
    unittest.main()
