"""Actions cache entries must not be saved once per run or once per ref."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_workflow_env import workflows


class CacheKeys(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = workflows()

    def forge_keys(self, run_id, deps):
        """Run the forge action's key step, standing in for the Actions expressions."""
        steps = self.files[".github/actions/forge/action.yml"]["runs"]["steps"]
        step, = [s for s in steps if s.get("id") == "key"]
        script = step["run"]
        for name, value in (("runner.os", "Linux"), ("runner.arch", "X64"),
                            ("github.run_id", run_id), ("github.run_attempt", "1")):
            script = script.replace("${{ %s }}" % name, value)
        env = {name: "x" for name in step["env"]}
        env.update({name: deps for name, value in step["env"].items() if "hashFiles(" in value})
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            output.touch()
            subprocess.run(["bash", "-eo", "pipefail", "-c", script], check=True,
                           env={**os.environ, **env, "GITHUB_OUTPUT": str(output)})
            return dict(line.split("=", 1) for line in output.read_text().splitlines())

    def test_forge_store_key_follows_its_inputs_and_not_the_run(self):
        first = self.forge_keys("1", "aaa")
        self.assertEqual(self.forge_keys("2", "aaa"), first)
        changed = self.forge_keys("1", "bbb")
        self.assertNotEqual(changed["primary"], first["primary"])
        # An older entry still restores after the inputs change.
        self.assertTrue(first["primary"].startswith(changed["fallback"]))

    def test_oracles_save_the_rust_cache_only_on_main(self):
        steps = self.files[".github/workflows/spock-oracles.yml"]["jobs"]["build"]["steps"]
        cache, = [s for s in steps if s.get("uses", "").startswith("Swatinem/rust-cache@")]
        self.assertEqual(cache["with"].get("save-if"), "${{ github.ref == 'refs/heads/main' }}")


if __name__ == "__main__":
    unittest.main()
