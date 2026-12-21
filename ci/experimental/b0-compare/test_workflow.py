"""Every piped step in the B0 workflows must fail when the left side fails."""
from pathlib import Path
import re
import unittest

WORKFLOWS = Path(__file__).resolve().parents[3] / ".github/workflows"


def steps(text: str) -> list[str]:
    return re.split(r"(?m)^      - ", text)


class Pipefail(unittest.TestCase):
    def test_every_piped_step_sets_pipefail(self) -> None:
        for path in sorted(WORKFLOWS.glob("b0-*.yml")):
            for step in steps(path.read_text()):
                if re.search(r"\|\s*tee\b", step):
                    self.assertIn("pipefail", step, f"{path.name}: {step.splitlines()[0]}")


if __name__ == "__main__":
    unittest.main()
