"""Exercise the F0022 comparison with temporary dumps in place of live adapters."""

import io
import json
import os
import subprocess
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import crosscheck
else:
    import crosscheck


RUST = (
    '{"state":{"pending":[["a","None"],["b","None"]]}}\n'
    '{"action":"State::put","args":["a","x"],"state":{"pending":[["a",{"Some":"x"}],["b","None"]]}}\n'
)
PEER = (
    '{"state":{"pending":{"b":null,"a":null}}}\n'
    '{"state":{"pending":{"b":null,"a":"x"}},"args":["a","x"],"action":"State::put"}\n'
)


class CrosscheckTest(unittest.TestCase):
    def run_check(self, change, expected=1, seeds=range(100)):
        def dump(command, *, env, **kwargs):
            folder = Path(env["SPOCK_DRIVE_DUMP"])
            folder.mkdir()
            trace = RUST if folder.name == "rust" else PEER
            for seed in seeds:
                (folder / f"{seed}.jsonl").write_text(trace)
            change(folder)
            return subprocess.CompletedProcess(command, 0)

        output = io.StringIO()
        with patch.dict(os.environ, SPOCK_BIN="spock"), patch.object(
            crosscheck.subprocess, "run", dump
        ), redirect_stdout(output), self.assertRaises(SystemExit) as exit_status:
            crosscheck.main()
        self.assertEqual(exit_status.exception.code, expected, output.getvalue())
        return output.getvalue()

    def test_options_and_maps_match_for_both_models(self):
        output = self.run_check(lambda folder: None, expected=0)
        for model in ("background", "hook"):
            self.assertIn(f"{model}: 100 seeds, 4 languages", output)

    def test_missing_rust_seed(self):
        def omit(folder):
            if folder.name == "rust":
                (folder / "99.jsonl").unlink()

        self.run_check(omit)

    def test_same_seed_missing_everywhere(self):
        self.run_check(lambda folder: (folder / "0.jsonl").unlink())

    def test_missing_peer_seed(self):
        def omit(folder):
            if folder.name == "python":
                (folder / "17.jsonl").unlink()

        self.assertIn("python: missing ['17.jsonl']", self.run_check(omit))

    def test_empty_and_narrowed_sweeps_never_report_success(self):
        for seeds in ([], [13]):
            with self.subTest(seeds=seeds):
                output = self.run_check(lambda folder: None, seeds=seeds)
                self.assertNotIn("100 seeds", output)

    def test_extra_peer_seed(self):
        def add(folder):
            if folder.name == "ruby":
                (folder / "100.jsonl").write_text(PEER)

        self.run_check(add)

    def test_empty_trace_everywhere(self):
        self.run_check(lambda folder: (folder / "42.jsonl").write_text(""))

    def test_boolean_is_not_integer_in_observation(self):
        def drift(folder):
            value = False if folder.name == "typescript" else 0
            event = {"state": {"pending": {"a": value}}}
            (folder / "12.jsonl").write_text(json.dumps(event) + "\n")

        self.run_check(drift)

    def test_duplicate_normalized_map_key(self):
        def duplicate(folder):
            if folder.name == "rust":
                trace = RUST.replace('[["a",', '[[{"Some":"a"},"None"],["a",')
                (folder / "9.jsonl").write_text(trace)

        self.assertIn("rust/9.jsonl:1: duplicate map key", self.run_check(duplicate))

    def test_duplicate_object_key(self):
        def duplicate(folder):
            if folder.name == "python":
                (folder / "5.jsonl").write_text(PEER.replace('"b":null', '"b":"x","b":null'))

        self.assertIn("python/5.jsonl:1: duplicate map key", self.run_check(duplicate))

    def test_empty_flush_arguments_are_not_a_map(self):
        def drift(folder):
            args = {} if folder.name == "ruby" else []
            event = {"action": "State::flush", "args": args, "state": {}}
            (folder / "1.jsonl").write_text(json.dumps(event) + "\n")

        self.run_check(drift)

    def test_adapter_failure_stops_comparison(self):
        failed = subprocess.CompletedProcess(["cargo"], 1, "", "adapter failed")
        with patch.dict(os.environ, SPOCK_BIN="spock"), patch.object(
            crosscheck.subprocess, "run", return_value=failed
        ), redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exit_status:
            crosscheck.main()
        self.assertEqual(exit_status.exception.code, "background: rust failed")

    def test_event_order_matters(self):
        def reverse(folder):
            if folder.name == "ruby":
                (folder / "3.jsonl").write_text("".join(reversed(PEER.splitlines(True))))

        self.run_check(reverse)


if __name__ == "__main__":
    unittest.main()
