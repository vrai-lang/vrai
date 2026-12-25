"""That the list of what a request may read is what the route loads. `just test`."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import verify
from make import PYTHON

# Prints the files that Python opens while the code of a request loads.
LOADS = """import json, os, sys
names = []
sys.addaudithook(lambda event, args: names.append(args[0]) if event == "open" and isinstance(args[0], str) else None)
sys.path[:0] = [sys.argv[1]]
import make
print(json.dumps(sorted({os.path.realpath(x) for x in names})))
"""


class Route(unittest.TestCase):
    def test_a_request_may_read_the_code_that_it_loads_and_the_list_names_no_other_code(self) -> None:
        with tempfile.TemporaryDirectory() as holder:
            # No compiled copy stands there, so each file is opened under its own name.
            said = subprocess.run([*PYTHON, "-X", f"pycache_prefix={holder}", "-c", LOADS, verify.HERE], check=True,
                                  capture_output=True, text=True, env=dict(os.environ, RECEIPTS="off")).stdout
            loaded = {x for x in json.loads(said) if verify.opened.within(x, verify.ROOT)}
            rules = verify.request_rules(Path(holder) / "tools", Path("/lean/bin/lean"), Path(holder) / "own", b'{"files": []}')
        self.assertEqual({x for x in loaded if not rules.reads(x)}, set())
        listed = {str((verify.propose.SYM / x).resolve()) for x in verify.ROUTE if x.endswith(".py")}
        self.assertEqual(listed - loaded, set())


if __name__ == "__main__":
    unittest.main()
