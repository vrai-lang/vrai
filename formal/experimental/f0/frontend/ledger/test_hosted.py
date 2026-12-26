"""The shares of the hosted baseline, the cap on Lean, and what its summary fails. `just hosted-test`."""
import contextlib
import fcntl
from hashlib import sha256
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import hosted
import hosted_times

SAFE = ("spock/examples/escrow_ghost.spock", "conserved_escrow")
HEAD = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=hosted.HERE, text=True).strip()


def fixture_times(keys: list[hosted.Key]) -> dict:
    manifest = hosted_times.TREE.here(hosted_times.general.CENSUS)
    return dict(run=1, commit=HEAD, policy=hosted.POLICY, census_sha256=sha256(manifest).hexdigest(),
                ms={f"{e}::{m}": i for i, (e, m) in enumerate(keys, 1)})


class Plan(unittest.TestCase):
    def test_every_identity_is_in_exactly_one_share(self) -> None:
        keys = hosted.chosen("baseline")
        self.assertEqual(len(keys), 294)
        self.assertCountEqual([k for share in hosted.shares(keys, hosted.SHARDS) for k in share], keys)

    def test_full_and_quick_use_measured_time(self) -> None:
        keys = list(hosted.ledger())
        data = fixture_times(keys)
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(hosted_times, "TIMES", Path(tmp) / "times"):
            hosted_times.TIMES.write_text(json.dumps(data))
            self.assertEqual(hosted.weights(), dict(zip(keys, range(1, 295))))
            quick = hosted.chosen("baseline quick")
            self.assertEqual(quick, keys[:-30])
            self.assertCountEqual([k for s in hosted.shares(quick, hosted.SHARDS) for k in s], quick)

    def test_long_requests_get_their_own_shards_and_ties_are_stable(self) -> None:
        keys = list(hosted.ledger())
        data = fixture_times(keys)
        data["ms"] = {f"{e}::{m}": 1000 if i < 2 else 1 for i, (e, m) in enumerate(keys)}
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(hosted_times, "TIMES", Path(tmp) / "times"):
            hosted_times.TIMES.write_text(json.dumps(data))
            shards = hosted.shares(keys, hosted.SHARDS)
            self.assertIn([keys[0]], shards)
            self.assertIn([keys[1]], shards)
            self.assertCountEqual(hosted.chosen("baseline quick"), sorted(keys[2:])[28:])

    def test_only_full_can_fall_back_without_measurements(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(hosted_times, "TIMES", Path(tmp) / "times"):
            keys = hosted.chosen("baseline")
            self.assertCountEqual([k for share in hosted.shares(keys, hosted.SHARDS) for k in share], keys)
            with self.assertRaisesRegex(SystemExit, "hosted-times"):
                hosted.chosen("baseline quick")

    def test_stale_incomplete_duplicate_or_invalid_costs_are_refused(self) -> None:
        data = fixture_times(list(hosted.ledger()))
        costs = data["ms"]
        key = next(iter(costs))
        missing = costs.copy()
        del missing[key]
        cases = [dict(census_sha256="0" * 64), dict(ms=missing), dict(ms=missing | {"other": 1})]
        cases += [dict(ms=costs | {key: value}) for value in [0, -1, True, 3.5, "1"]]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(hosted_times, "TIMES", Path(tmp) / "times"):
            for case in cases:
                hosted_times.TIMES.write_text(json.dumps(data | case))
                with self.assertRaises(SystemExit):
                    hosted.shares(hosted.chosen("baseline"), hosted.SHARDS)
            hosted_times.TIMES.write_text('{"ms": {}, "ms": {}}')
            with self.assertRaisesRegex(SystemExit, "duplicate"):
                hosted.chosen("baseline quick")

    def test_refresh_requires_complete_rows_of_the_run(self) -> None:
        keys = list(hosted.ledger())[:2]
        with tempfile.TemporaryDirectory() as tmp:
            found = Path(tmp)
            shard = found / "f0-baseline-shard-0"
            shard.mkdir()
            for i, (entry, model) in enumerate(keys):
                row = dict(entry=entry, model=model, ms=i + 1, commit=HEAD, policy=hosted.POLICY,
                           result=dict(status="unverified", reason="resource limit"))
                (shard / f"row-{i}.json").write_text(json.dumps(row))
            self.assertEqual(hosted_times.collect(found, 1, HEAD, keys), fixture_times(keys))
            for change in [dict(commit="0" * 40), dict(policy="0" * 64), dict(error="no result"),
                           dict(partial=True), dict(entry=keys[0][0], model=keys[0][1])]:
                (shard / "row-1.json").write_text(json.dumps(row | change))
                with self.assertRaisesRegex(SystemExit, "timing"):
                    hosted_times.collect(found, 1, HEAD, keys)
            (shard / "row-1.json").unlink()
            with self.assertRaisesRegex(SystemExit, "stale"):
                hosted_times.collect(found, 1, HEAD, keys)

    def test_a_trial_takes_the_named_models_only(self) -> None:
        self.assertEqual(hosted.chosen("baseline escrow_ghost::conserved_escrow"), [SAFE])

    def test_what_is_not_listed_is_refused(self) -> None:
        for run in ("", "all", "baseline no::such", "baseline quick escrow_ghost::leaked_fee"):
            with self.assertRaises(SystemExit):
                hosted.chosen(run)


class Cap(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        real = Path(tmp.name) / "real"
        real.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        real.chmod(0o755)
        self.cap = Path(tmp.name) / "cap"
        hosted.cap(self.cap, "/bin/echo", real)

    def lean(self, *args: str, timeout: float = 30) -> list[str]:
        return subprocess.check_output([self.cap / "lean", *args], text=True, timeout=timeout).splitlines()

    def test_every_limit_above_the_cap_is_lowered(self) -> None:
        self.assertEqual(self.lean("-j1", "-M8192", "-M4096", "-o", "a b"),
                         ["-j1", f"-M{hosted.LIMIT_MB}", "-M4096", "-o", "a b"])
        found = subprocess.check_output([self.cap / "elan", "which", "lean"], text=True)
        self.assertEqual(found.strip(), str(self.cap / "lean"))

    def test_a_process_at_the_cap_waits_for_the_one_that_runs(self) -> None:
        with (self.cap / "slot.lock").open("w") as running:
            fcntl.flock(running, fcntl.LOCK_EX)
            self.assertEqual(self.lean("-M4096"), ["-M4096"])
            with self.assertRaises(subprocess.TimeoutExpired):
                self.lean("-M8192", timeout=1)
        self.assertEqual(self.lean("-M8192"), [f"-M{hosted.LIMIT_MB}"])


class Summary(unittest.TestCase):
    """One identity without a verdict of a lane or of the CLI, with a result made up for it."""

    def setUp(self) -> None:
        want = hosted.ledger()
        self.key = next(k for k, r in want.items() if r["cli"] == "unverified" and r["outcome"] not in hosted.merge["DONE"])
        self.run = f"baseline {hosted.named(self.key)}"

    def held(self, result: dict | None, **more: object) -> tuple[int, str]:
        with tempfile.TemporaryDirectory() as tmp:
            found = Path(tmp) / "found"
            found.mkdir()
            if result is not None:
                one = dict(entry=self.key[0], model=self.key[1], ms=5, cpu_s=1.0, peak_mb=100,
                           ordinary="not asked", commit=HEAD, policy=hosted.POLICY, result=result)
                (found / "row-0-0.json").write_text(json.dumps(one | more))
            with contextlib.redirect_stdout(io.StringIO()):
                code = hosted.summary(self.run, found, Path(tmp) / "out")
            return code, (Path(tmp) / "out/summary.md").read_text()

    def test_quick_checks_selected_rows_and_cannot_supply_a_baseline(self) -> None:
        want = hosted.ledger()
        skipped = [k for k in want if k != self.key][:30]
        keys = [self.key, *skipped]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(hosted_times, "TIMES", Path(tmp) / "times"), \
                mock.patch.object(hosted, "ledger", return_value={k: want[k] for k in keys}), \
                contextlib.redirect_stdout(io.StringIO()):
            hosted_times.TIMES.write_text(json.dumps(fixture_times(keys)))
            found = Path(tmp) / "found"
            found.mkdir()
            path = found / "quick-0-0.json"
            row = dict(entry=self.key[0], model=self.key[1], ms=5, cpu_s=1.0, peak_mb=100, ordinary="not asked",
                       commit=HEAD, policy=hosted.POLICY, partial=True, result=dict(status="unverified", reason="x"))
            path.write_text(json.dumps(row))
            out = Path(tmp) / "out"
            self.assertEqual(hosted.summary("baseline quick", found, out), 0)
            self.assertEqual(list(out.iterdir()), [out / "summary.md"])
            report = (out / "summary.md").read_text()
            self.assertIn("Partial quick run", report)
            self.assertNotIn("CLI status", report)
            self.assertCountEqual([line for line in report.splitlines() if line.startswith("- ")],
                                  [f"- `{entry}::{model}`" for entry, model in skipped])
            with self.assertRaisesRegex(SystemExit, "partial"):
                hosted.summary("baseline", found, Path(tmp) / "full")
            with self.assertRaisesRegex(SystemExit, "partial"):
                hosted.record(found)
            changed = dict(status="assumptions-checked", semantics="v1.1", assumptions=[1], omitted=[])
            path.write_text(json.dumps(row | dict(result=changed)))
            self.assertEqual(hosted.summary("baseline quick", found, Path(tmp) / "changed"), 1)
            self.assertIn("status unverified → assumptions-checked", (Path(tmp) / "changed/summary.md").read_text())
            path.rename(found / "row-0-0.json")
            with self.assertRaisesRegex(SystemExit, "partial"):
                hosted.record(found)
            self.assertEqual(hosted.summary("baseline quick", found, Path(tmp) / "missing"), 1)
            self.assertIn("no result", (Path(tmp) / "missing/summary.md").read_text())

    def test_a_result_as_in_the_ledger_passes(self) -> None:
        code, text = self.held(dict(status="unverified", reason="resource limit"))
        self.assertEqual(code, 0, text)

    def test_a_missing_row_fails(self) -> None:
        code, text = self.held(None)
        self.assertEqual(code, 1)
        self.assertIn("no result", text)

    def test_a_differing_status_fails(self) -> None:
        code, text = self.held(dict(status="assumptions-checked", semantics="v1.1", assumptions=[1], omitted=[]))
        self.assertEqual(code, 1)
        self.assertIn("status unverified → assumptions-checked", text)

    def test_a_projection_reports_only_the_matching_attempts_reason(self) -> None:
        result = next(c["result"] for c in hosted.merge["read_claims"]().values()
                      if c["result"]["status"] == "verified-projected")
        selected = dict(status=result["status"], statement=result["receipt"]["statement"],
                        omitted=result["scope"]["omitted"], reason="selected projection")
        other = dict(selected, omitted=[["unrelated", 1]], reason="discarded projection")
        code, text = self.held(result, attempts=[selected, other], ordinary="agrees")
        self.assertEqual(code, 1)  # Reporting the cause cannot turn a different status into agreement.
        self.assertIn("selected projection", text)
        self.assertNotIn("discarded projection", text)

    def test_a_process_over_the_cap_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="resource limit"), peak_mb=hosted.LIMIT_MB)
        self.assertEqual(code, 1)
        self.assertIn(f"used {hosted.LIMIT_MB} MB", text)

    def test_a_proof_near_the_limit_of_cpu_is_named(self) -> None:
        line = dict(route="proposed", status="verified-full", wall_s=1.0)
        refused = dict(status="unverified", reason="resource limit")
        near = hosted.NEAR_SECONDS
        code, text = self.held(refused, attempts=[line | dict(proof_cpu_s=near + 1)])
        self.assertEqual(code, 0, text)
        self.assertIn(f"their 600: 1.", text)
        self.assertIn(f"- {hosted.named(self.key)}: {near + 1} CPU s, verified-full", text)
        self.assertIn("their 600: 0.", self.held(refused, attempts=[line | dict(proof_cpu_s=near)])[1])

    def test_a_search_near_its_limit_of_cpu_is_named(self) -> None:
        line = dict(route="proposed", status="unverified", wall_s=1.0)
        refused = dict(status="unverified", reason="resource limit")
        near = hosted.NEAR_DISCOVERY
        text = self.held(refused, attempts=[line | dict(discovery_cpu_s=near + 1)])[1]
        self.assertIn("their 120: 1.", text)
        self.assertIn(f"- {hosted.named(self.key)}: {near + 1} CPU s, unverified", text)
        self.assertIn("their 120: 0.", self.held(refused, attempts=[line | dict(discovery_cpu_s=near)])[1])

    def test_a_row_of_another_policy_fails(self) -> None:
        refused = dict(status="unverified", reason="resource limit")
        code, text = self.held(refused, policy="0" * 64)
        self.assertEqual(code, 1)
        self.assertIn("a row of another policy", text)
        self.assertIn(f"Policy of the proposer {hosted.POLICY}.", text)

    def test_only_a_full_proof_by_induction_from_the_proposer_is_a_candidate(self) -> None:
        full = dict(status="verified-full", engine="induction", receipt=dict(invariants="proposed"))
        row = dict(commit=HEAD, policy=hosted.POLICY, ordinary="agrees", result=full)
        self.assertTrue(hosted.candidate(row, HEAD))
        for other in [dict(status="verified-full-constrained"), dict(status="verified-projected"),
                      dict(engine="finite"), dict(receipt=dict(invariants="declared")), dict(receipt={})]:
            with self.subTest(other=other):
                self.assertFalse(hosted.candidate(row | dict(result=full | other), HEAD))
        self.assertFalse(hosted.candidate(dict(error="no result"), HEAD))

    def test_a_stale_or_failed_row_is_in_no_list_of_candidates(self) -> None:
        """The artifacts of a failed summary are kept, so the list itself has to leave it out."""
        full = dict(status="verified-full", engine="induction", semantics="v1.1",
                    receipt=dict(invariants="proposed", request="0" * 64, statement="SourceStatementV11.Claim"))
        item = f"record:{self.key[0]}::{self.key[1]}"
        row = dict(entry=self.key[0], model=self.key[1], ms=5, cpu_s=1.0, peak_mb=100, ordinary="agrees", commit=HEAD,
                   policy=hosted.POLICY, result=full)
        for name, other, listed in [("as it should be", {}, True), ("another commit", dict(commit="0" * 40), False),
                                    ("no commit", dict(commit=None), False),
                                    ("another policy", dict(policy="0" * 64), False),
                                    ("no policy", dict(policy=None), False), ("an error", dict(error="ended"), False),
                                    ("the ordinary check disagrees", dict(ordinary="FAILED: no"), False),
                                    ("the ordinary check was not asked", dict(ordinary="not asked"), False)]:
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                found, out = Path(tmp) / "found", Path(tmp) / "out"
                found.mkdir()
                (found / "row-0-0.json").write_text(json.dumps(row | other))
                with contextlib.redirect_stdout(io.StringIO()):
                    hosted.summary(self.run, found, out)
                self.assertEqual((out / "candidates.txt").read_text(), f"{item}\n" if listed else "")
                self.assertIn(f"from the source alone: {int(listed)}.", (out / "summary.md").read_text())

    def test_a_reason_of_several_lines_stays_in_its_row_of_the_table(self) -> None:
        _, text = self.held(dict(status="unverified", reason="a fact is lost\r\n  at | x\nand\rmore"),
                            peak_mb=hosted.LIMIT_MB)
        (row,) = [line for line in text.split("\n") if "a fact is lost" in line]
        self.assertTrue(row.startswith("| ") and row.endswith(" |"), repr(row))
        self.assertNotIn("\r", row)

    def test_a_disagreement_of_the_ordinary_check_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="x"), ordinary="FAILED AssertionError")
        self.assertEqual(code, 1)

    def test_a_row_of_another_commit_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="x"), commit="0" * 40)
        self.assertEqual(code, 1, text)
        self.assertIn("another commit", text)

    def test_a_row_without_a_commit_fails(self) -> None:
        code, text = self.held(dict(status="unverified", reason="x"), commit=None)
        self.assertEqual(code, 1, text)
        self.assertIn("no commit", text)

    def test_a_conclusion_that_the_ordinary_check_was_not_asked_about_fails(self) -> None:
        code, text = self.held(dict(status="assumptions-checked", semantics="v1.1", assumptions=[1], omitted=[]))
        self.assertIn("the ordinary check was not asked", text)

    def test_a_second_result_is_named_in_the_summary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            one = dict(entry=self.key[0], model=self.key[1], ms=5, cpu_s=1.0, peak_mb=100, ordinary="not asked",
                       commit=HEAD, policy=hosted.POLICY, result=dict(status="unverified", reason="x"))
            for name in ("row-0-0.json", "row-1-0.json"):
                (Path(tmp) / name).write_text(json.dumps(one))
            with contextlib.redirect_stdout(io.StringIO()):
                code = hosted.summary(self.run, Path(tmp), Path(tmp) / "out")
            self.assertEqual(code, 1)
            self.assertIn("a second one", (Path(tmp) / "out/summary.md").read_text())


class Row(unittest.TestCase):
    def test_a_checker_that_reports_a_lost_log_fails_its_row(self) -> None:
        """`check.py` says on stderr that a line of its log is lost, and `spock` passes that on."""
        profile = hosted.corpus(Path("-"), Path("-"))["PROFILE"]
        said = dict(experimental=True, unsigned=True, profile=profile, model=SAFE[1],
                    result=dict(status="unverified", reason="x", scope=None))
        exit_code = hosted.corpus(Path("-"), Path("-"))["EXIT"]["unverified"]
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp) / "spock"
            binary.write_text(f"#!/bin/sh\necho 'attempt log: lost' >&2\necho '{json.dumps(said)}'\nexit {exit_code}\n")
            binary.chmod(0o755)
            with mock.patch.dict(os.environ), self.assertRaisesRegex(AssertionError, "attempt log: lost"):
                hosted.row(binary, Path(tmp), SAFE)


class Optimized(unittest.TestCase):
    """corpus.py judges a claim with assertions, which PYTHONOPTIMIZE removes."""

    def judged(self, more_states: int, optimize: str) -> int:
        """The exit of `summary` for a violation that differs from the ledger's only in the length of its trace."""
        module = hosted.corpus(Path("-"), Path("-"))
        key, want = next(
            (k, module["expected"](k)) for k, r in hosted.ledger().items()
            if (r["cli"], r["outcome"], r["cli_steps"], r["cli_refines"]) == ("refuted", "violation", "-", "-"))
        result = dict(status="refuted", engine="finite", semantics="v1.1", failure=want["failure"],
                      states=want["states"] + more_states,
                      scope={name: want[name] for name in ("omitted", "constraints", "pending")})
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "row-0-0.json").write_text(json.dumps(dict(
                entry=key[0], model=key[1], ms=5, cpu_s=1.0, peak_mb=100, ordinary="agrees", commit=HEAD,
                policy=hosted.POLICY, result=result)))
            return subprocess.run(
                [sys.executable, "-B", hosted.HERE / "hosted.py", "summary", tmp, Path(tmp) / "out"],
                env=dict(os.environ, RUN=f"baseline {hosted.named(key)}", PYTHONOPTIMIZE=optimize),
                capture_output=True).returncode

    def test_a_claim_that_contradicts_the_ledger_fails_however_python_runs(self) -> None:
        self.assertEqual(self.judged(0, ""), 0)
        self.assertEqual(self.judged(1, ""), 1)
        for optimize in ("1", "2"):
            self.assertNotEqual(self.judged(1, optimize), 0, f"PYTHONOPTIMIZE={optimize}")


if __name__ == "__main__":
    unittest.main()
