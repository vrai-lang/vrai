"""The plan of the hosted jobs, the choice of pieces, what an assembly refuses and what a summary fails.
`just hosted-test`."""
import contextlib
import csv
import io
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import threading
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
import unittest
from pathlib import Path
from unittest import mock

import general
import hosted
import slots
import toy

sys.path.append(str(Path(__file__).resolve().parents[1]))
from suite_files import files, require_unique  # noqa: E402

EXPECTED = Path(__file__).resolve().parent / "hosted_suites"


def additional_suites(directory: Path, existing: list[str]) -> list[str]:
    added = []
    for path in files(directory, ".txt"):
        suites = path.read_text(encoding="utf-8").splitlines()
        if not suites or not all(name.isidentifier() for name in suites):
            raise ValueError(f"invalid suite list: {path}")
        added.extend(suites)
    require_unique([*existing, *added])
    return added


def names(jobs: list) -> list:
    return [j["name"] for j in jobs]


class Plan(unittest.TestCase):
    def test_all_targets_are_each_proved_once(self) -> None:
        jobs = hosted.plan("all")
        targets = [hosted.named(r) for r in hosted.table(hosted.HERE / "targets.tsv")]
        whole = [j["name"] for j in jobs["proofs"]]
        self.assertCountEqual(whole + names(jobs["split"]), targets)
        self.assertEqual(len({j["id"] for j in jobs["proofs"] + jobs["split"]}), len(targets))

    def test_a_heavy_target_has_one_job_for_each_share(self) -> None:
        jobs = hosted.plan("ewd998::five")
        self.assertEqual(jobs["proofs"], [])
        (heavy,) = jobs["split"]
        self.assertGreater(heavy["shards"], 1)
        self.assertEqual([j["shard"] for j in jobs["pieces"]], list(range(heavy["shards"])))

    def test_suites_and_the_mutants_of_one_model(self) -> None:
        jobs = hosted.plan("controls mutants:barriers::six,controls")
        self.assertEqual([(j["name"], j["models"]) for j in jobs["proofs"]],
                         [("controls", ""), ("mutants", "barriers::six")])
        everything = hosted.plan("mutants mutants:barriers::six")
        self.assertEqual([(j["name"], j["models"]) for j in everything["proofs"]], [("mutants", "")])

    def test_the_audit_of_a_model_does_not_stand_in_for_its_controls(self) -> None:
        jobs = hosted.plan("general general:barriers::six general:fifo::three_messages general:barriers::six")
        self.assertEqual([(j["name"], j["models"]) for j in jobs["proofs"]],
                         [("general", ""), ("general", "barriers::six"), ("general", "fifo::three_messages")])
        self.assertEqual(len({j["id"] for j in jobs["proofs"]}), 3)

    def test_suites_hold_the_proofs_of_other_directories_and_their_controls(self) -> None:
        planned = names(hosted.plan("all suites")["proofs"])
        expected = [
            "toy", "controls", "weak", "diagnose", "edges", "general", "constraints", "refines", "mutants",
            "progress", "progress_controls", "progress_check", "progress_check_controls", "progress_auto",
            "progress_auto_controls", "progress_proposed", "past", "past_controls", "branch", "branch_controls",
            "prob", "prob_controls", "confined", "confined_controls", "number", "limits", "family", "auto", "origin",
            "generic", "assume", "handle", "imports", "library", "compose",
        ]
        for suite in expected + additional_suites(EXPECTED, expected):
            self.assertEqual(planned.count(suite), 1, suite)
        self.assertTrue(hosted.feedback_suites()["origin"].strace)

    def test_the_controls_of_the_reader_run_with_their_engines(self) -> None:
        suites = hosted.feedback_suites()
        self.assertEqual(suites["library"].build, "generic")
        controls = {"generic", "assume", "handle", "imports", "library", "compose"}
        self.assertEqual(set(hosted.plan("suites")["compared"]), controls)
        self.assertEqual(hosted.plan("all toy mutants:barriers::six")["compared"], [])
        self.assertEqual(hosted.plan("generic toy")["compared"], ["generic"])
        with tempfile.TemporaryDirectory() as holder, mock.patch.dict(os.environ, ENGINES=holder):
            root = Path(holder).resolve()
            (root / "spock-upstream").write_text("")
            self.assertEqual(hosted.engines("generic", suites["generic"]), [root / "spock-upstream"])
            self.assertEqual(hosted.engines("toy", suites["toy"]), [])
            with self.assertRaisesRegex(SystemExit, "no engine spock-narrow"):
                hosted.engines("imports", suites["imports"])
            with mock.patch.dict(os.environ, ENGINES=""), self.assertRaisesRegex(SystemExit, "nothing would be compared"):
                hosted.suite(dict.fromkeys(("build", "out", "lean", "dump", "writer"), root / "none"), "generic", [])
            self.assertFalse((root / "none").exists())

    def test_a_measurement_runs_only_by_its_name(self) -> None:
        self.assertNotIn("cost", names(hosted.plan("all suites")["proofs"]))
        self.assertEqual(names(hosted.plan("cost")["proofs"]), ["cost"])

    def test_each_request_of_the_proposer_is_a_job(self) -> None:
        source = "formal/experimental/f0/frontend/v11_sym/auto/development/lease.spock"
        jobs = hosted.plan(f"auto auto:{source}::six auto:{source}::careless auto:{source}::six")["proofs"]
        self.assertEqual([(j["name"], j["models"]) for j in jobs],
                         [("auto", ""), ("auto", f"{source}::six"), ("auto", f"{source}::careless")])
        self.assertEqual(len({j["id"] for j in jobs}), 3)
        self.assertFalse(any(c in j["id"] for j in jobs for c in ":/"))

    def test_recorded_requests_share_jobs_and_a_run_with_nothing_else(self) -> None:
        sources = sorted((hosted.ROOT / "spock/specs").glob("*.spock"))[:hosted.RECORDS + 1]
        items = [f"record:{path.relative_to(hosted.ROOT)}::m" for path in sources]
        jobs = hosted.plan(" ".join([*items, items[0]]))
        self.assertEqual([job["requests"].split() for job in jobs["records"]], [items[:-1], items[-1:]])
        self.assertEqual((jobs["proofs"], jobs["split"], jobs["pieces"]), ([], [], []))
        self.assertEqual(hosted.plan("controls")["records"], [])
        for other in ("controls", "suites", "fifo::three_messages", "mutants:barriers::six", "general:barriers::six",
                      items[0].replace("record:", "auto:")):
            with self.subTest(other=other), self.assertRaisesRegex(SystemExit, "takes nothing else"):
                hosted.plan(f"{items[0]} {other}")

    def test_what_is_not_listed_is_refused(self) -> None:
        for run in ("", "nothing::here", "controls;true", "mutants:nothing::here", "general:nothing::here",
                    "controls:barriers::six", "$(true)", "auto:nothing.spock::here", "auto:/etc/hosts::x",
                    "auto:spock/../README.md::x", "auto:formal", "record:nothing.spock::here", "record:formal"):
            with self.subTest(run=run), self.assertRaises(SystemExit):
                hosted.plan(run)

    def test_a_source_outside_the_repository_is_refused(self) -> None:
        inside = hosted.HERE / "auto/development/lease.spock"
        with tempfile.TemporaryDirectory() as holder:
            outside = Path(holder).resolve() / "lease.spock"
            outside.write_text(inside.read_text())
            for path in (outside, inside):  # a source is named from the root of the repository, and never by its whole path
                with self.subTest(path=path), self.assertRaises(SystemExit):
                    hosted.plan(f"auto:{path}::six")


class SuiteRegistrations(unittest.TestCase):
    RECORD = "record:spock/specs/fifo.spock::three_messages"
    EXTRA = '{"script":"v11_sym/toy.py","writer":false,"schedule":"suites"}'

    def setUp(self) -> None:
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.directory = Path(holder.name) / "suites"
        patch = mock.patch.object(hosted, "SUITE_DIR", self.directory)
        patch.start()
        self.addCleanup(patch.stop)

    def test_a_file_adds_one_scheduled_job_and_no_record_work(self) -> None:
        shutil.copytree(hosted.HERE / "suites", self.directory)
        before = hosted.plan("all suites")
        record = hosted.plan(self.RECORD)
        (self.directory / "999-extra.json").write_text(self.EXTRA)
        before["proofs"].append(dict(kind="suite", name="extra", id="extra", models=""))
        self.assertEqual(hosted.plan("all suites"), before)
        self.assertEqual(hosted.plan(self.RECORD), record)

    def test_a_suite_cannot_overwrite_the_artifact_of_a_target(self) -> None:
        self.directory.mkdir()
        (self.directory / "010-fifo_three_messages.json").write_text(self.EXTRA)
        with self.assertRaisesRegex(SystemExit, "duplicate artifact"):
            hosted.plan("fifo::three_messages suites")

    def test_every_entry_must_be_a_valid_suite_even_when_not_selected(self) -> None:
        self.directory.mkdir()
        (self.directory / "010-toy.json").write_text(self.EXTRA)
        for filename, contents in (
            ("999-other.json", ""), ("999-other.json", "{}"), ("999-toy.json", self.EXTRA),
            ("999-record.json", self.EXTRA), ("999-record_more.json", self.EXTRA),
            ("999-record:spoof.json", self.EXTRA), ("999-all.json", self.EXTRA),
            ("999-suites.json", self.EXTRA), ("999-baseline.json", self.EXTRA), ("999-cli.json", self.EXTRA),
            (".hidden", self.EXTRA), ("999-other.json", self.EXTRA.replace("false", '"false"')),
            ("999-other.json", self.EXTRA.replace("false", 'false,"writer":true')),
            ("999-other.json", self.EXTRA.replace("suites", "off")),
            ("999-other.json", self.EXTRA.replace("toy.py", "missing.py")),
            ("999-other.json", self.EXTRA.replace("false", 'false,"engines":[]')),
            ("999-other.json", self.EXTRA.replace("false", 'false,"disabled":true')),
            ("999-unreadable.json", None),
        ):
            path = self.directory / filename
            if contents is None:
                path.symlink_to("absent")
            else:
                path.write_text(contents)
            with self.subTest(file=filename, data=contents):
                with self.assertRaises(SystemExit) as error:
                    hosted.plan("toy")
                self.assertIn(filename, str(error.exception))
            path.unlink()

    def test_record_plan_and_summary_need_no_suite_directory(self) -> None:
        root = self.directory.parent
        with self.assertRaises(SystemExit):
            hosted.plan("suites")
        self.directory.mkdir()
        with self.assertRaises(SystemExit):
            hosted.plan("suites")
        (self.directory / "001-broken.json").write_text("")
        for run in (self.RECORD + " suites", "toy," + self.RECORD):
            with self.assertRaisesRegex(SystemExit, "takes nothing else"):
                hosted.plan(run)
            with self.assertRaisesRegex(SystemExit, "takes nothing else"):
                hosted.summary(run, root, root / "out")
        self.assertEqual(hosted.plan(self.RECORD)["records"], [dict(id="record-0", requests=self.RECORD)])
        place = root / "f0-result-record-0/out"
        place.mkdir(parents=True)
        (place / "records.tsv").write_text(f"request\tverdict\twhy\n{self.RECORD}\twithheld\twhy\n")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(hosted.summary(self.RECORD, root, root / "out"), 0)


class SuiteFiles(unittest.TestCase):
    def test_new_expectations_extend_the_original_list_once(self) -> None:
        with tempfile.TemporaryDirectory() as holder:
            directory = Path(holder)
            existing = ["family"]
            self.assertEqual(additional_suites(directory, existing), [])
            extra = directory / "pair.txt"
            extra.write_text("toy\ncontrols\n")
            self.assertEqual(additional_suites(directory, existing), ["toy", "controls"])
            for contents in ("family", "toy\ntoy", "", "toy\n controls"):
                extra.write_text(contents)
                with self.subTest(contents=contents), self.assertRaises(ValueError):
                    additional_suites(directory, existing)
            extra.write_text("toy")
            (directory / "second.txt").write_text("toy")
            with self.assertRaisesRegex(ValueError, "duplicate name: toy"):
                additional_suites(directory, existing)


class Shares(unittest.TestCase):
    def test_every_module_is_in_one_share_and_the_weights_are_even(self) -> None:
        loads = [0.0] * 3
        for run in ({"Start0": 5}, {"Startframe0": 1}, {f"Step{i}": 1 + i * i % 40 for i in range(50)}, {"Edge0": 9}):
            shares = hosted.deal(loads, run)
            self.assertCountEqual([name for share in shares for name in share], run)
        self.assertLessEqual(max(loads) - min(loads), 40)  # the heaviest module


# In place of Lean: it reaches the memory limit with more than two theorems, and otherwise checks nothing.
LEAN = f"""#!{sys.executable} -IS
import sys
text = open(sys.argv[-1]).read()
if text.count("theorem ") > 2:
    sys.exit("(kernel) excessive memory consumption detected")
open(sys.argv[-1].replace(".lean", ".olean"), "w").write(text)
"""


class Split(unittest.TestCase):
    """The jobs of a heavy target, from the prepared directory to the row of its result. Only Lean has a double."""
    NAME, DATA = "ewd998::five", "def data := 0\n"
    THIRD = hosted.prove["GROUP"] // 3  # three theorems of this weight share a module

    def setUp(self) -> None:
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.root = Path(holder.name).resolve()
        self.lean = self.root / "lean"
        self.lean.write_text(LEAN)
        self.lean.chmod(0o755)
        made = self.root / "prepared" / hosted.ident(self.NAME)
        made.mkdir(parents=True)
        for name, text in (("Data.lean", self.DATA), ("Data.olean", "data"), ("Data.log", ""), ("cert.json", "{}"),
                           ("stages.tsv", "Data\t1.00\t700\n")):
            (made / name).write_text(text)
        (made.parent / "state.json").write_text(json.dumps(dict(sizes={})))

    def prove(self, runs: dict[str, int]) -> list[dict]:
        """Check these runs, each of so many theorems, in two shares. Returns what each share says of itself."""
        def proof(model: hosted.Model) -> None:
            model.hint()
            model.module("Data", self.DATA)
            for name, count in runs.items():
                model.theorems(name, ["claim"] * count, [self.THIRD] * count)
            model.record.update(outcome="safe", audit_roots=1)

        patch = mock.patch.object(hosted.Model, "prove", proof)
        patch.start()
        self.addCleanup(patch.stop)
        for shard in range(2):
            with contextlib.redirect_stdout(io.StringIO()):
                hosted.pieces(self.paths(f"share{shard}"), self.NAME, self.root / "prepared", shard, 2)
        return [json.loads((self.root / f"share{shard}/share.json").read_text()) for shard in range(2)]

    def paths(self, out: str) -> dict[str, Path]:
        return dict(build=self.root / "build", out=self.root / out, lean=self.lean)

    def assemble(self, out: str) -> dict[str, str]:
        shares = [self.root / "share0", self.root / "share1"]
        with contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exit:
            hosted.assemble(self.paths(out), self.NAME, self.root / "prepared", shares)
        row = hosted.one(self.root / out / "results.tsv")
        self.assertEqual(bool(exit.exception.code), row["outcome"] != "safe")
        return row

    def test_a_group_that_reached_the_memory_limit_is_assembled_from_its_pieces(self) -> None:
        shares = self.prove({"step": 8})  # two groups of three and one of two
        row = self.assemble("whole")
        self.assertEqual(row["outcome"], "safe", row["detail"])
        made = {p.stem for p in (self.root / "whole" / hosted.ident(self.NAME)).glob("Step*.olean")}
        self.assertEqual(made, {*(f"Step{g}Alone{i}" for g in range(2) for i in range(3)), "Step2"})
        # One of the pieces is not shipped. That its group reached the limit is no excuse.
        share = next(i for i, s in enumerate(shares) if "Step0Alone1" in s["pieces"])
        del shares[share]["pieces"]["Step0Alone1"]
        (self.root / f"share{share}/share.json").write_text(json.dumps(shares[share]))
        row = self.assemble("lost")
        self.assertEqual((row["outcome"], row["detail"]), ("open", "Step0Alone1: no job checked this piece"))

    def test_runs_of_one_group_do_not_all_go_to_the_first_share(self) -> None:
        shares = self.prove({name: 2 for name in ("startframe", "start", "own", "step")})
        self.assertEqual([len(s["pieces"]) for s in shares], [2, 2])
        self.assertEqual(self.assemble("whole")["outcome"], "safe")


# In place of Lean: it fails if another copy of it runs at the same time.
ALONE = f"""#!{sys.executable} -IS
import os, sys, time
held = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "held")
try:
    os.mkdir(held)
except FileExistsError:
    sys.exit("a second process ran at the same time")
time.sleep(0.1)
os.rmdir(held)
"""


class Slots(unittest.TestCase):
    def test_the_caps_that_run_together_fit_in_memory(self) -> None:
        self.assertEqual(slots.fitting(15_989), 1)  # a 16 GB runner
        self.assertEqual(slots.fitting(7_900), 1)  # smaller than the cap: one, not none
        self.assertEqual(slots.fitting(65_536), 8)
        self.assertEqual(hosted.prove["MEMORY"], slots.MEMORY)

    def test_a_shared_machine_runs_at_most_four_and_a_runner_what_fits(self) -> None:
        def processes(physical_mb: int, environ: dict[str, str]) -> int:
            """What `slots.LEAN` lets run at once on a machine of that size."""
            sizes = {"SC_PAGE_SIZE": 1 << 20, "SC_PHYS_PAGES": physical_mb}
            with mock.patch.dict(os.environ, environ, clear=True), mock.patch("os.sysconf", sizes.__getitem__):
                lean = runpy.run_path(slots.__file__)["LEAN"]
            count = 0
            while lean.acquire(blocking=False):
                count += 1
            return count

        github = {"GITHUB_ACTIONS": "true"}
        self.assertEqual(processes(131_072, {}), 4)  # 16 would fit, and be the whole machine
        self.assertEqual(processes(24_000, {}), 3)
        self.assertEqual(processes(131_072, github), 16)
        for environ in ({}, github):
            self.assertEqual(processes(15_989, environ), 1)

    def test_both_ways_to_start_lean_share_the_slots(self) -> None:
        with tempfile.TemporaryDirectory() as holder, mock.patch.object(slots, "LEAN", threading.BoundedSemaphore(1)):
            root = Path(holder).resolve()
            lean = root / "lean"
            lean.write_text(ALONE)
            lean.chmod(0o755)
            model = hosted.Model.__new__(hosted.Model)
            model.paths, model.dir = dict(build=root, lean=lean), root
            model.cpu, model.peak, model.lock, model.costs = 0.0, 0.0, threading.Lock(), {}
            checker = toy.Lean(root, lean, root)
            with ThreadPoolExecutor(4) as pool:
                piece = [pool.submit(model.run, f"Piece{i}", [], slots.MEMORY) for i in range(2)]
                small = [pool.submit(checker.module, root, f"Toy{i}", "") for i in range(2)]
            self.assertEqual([job.result() for job in piece], ["", ""])
            self.assertEqual([job.result() for job in small], [(0, ""), (0, "")])


class GeneralControls(unittest.TestCase):
    def run_forms(self, jobs: int, compiler: Callable[[str, int, float], subprocess.CompletedProcess]) -> list[str]:
        # Use the real generation and pool. Only the external Lean process is replaced.
        with tempfile.TemporaryDirectory() as holder, mock.patch.dict(os.environ, GITHUB_ACTIONS="true", JOBS=str(jobs)):
            root = Path(holder)
            model = hosted.Model(general.row("resting", "window.spock"), dict(out=root))
            audits = general.Audits(dict(out=root, build=root, lean=root / "lean"))
            hints = " ".join(f"hint{i}" for i in range(4 * general.EACH))
            slot = threading.BoundedSemaphore(1)

            def lean(command: list, **options: object) -> subprocess.CompletedProcess:
                name = command[-1]
                cap = int(next(arg[2:] for arg in command if str(arg).startswith("-M")))
                self.assertFalse(slot.acquire(blocking=False), "control escaped the proof memory limit")
                if name == "FormsWritten.lean":
                    return subprocess.CompletedProcess(command, 0, f"NAMES {hints}")
                return compiler(name, cap, options["timeout"])

            with mock.patch.object(slots, "LEAN", slot), mock.patch.object(subprocess, "run", lean):
                try:
                    return general.many(audits, model, "Forms", *general.FORMS[1:])[1]
                finally:
                    self.assertTrue(slot.acquire(blocking=False), "control leaked the Lean slot")

    def test_hosted_forms_share_one_slot_and_keep_every_module(self) -> None:
        pair = threading.Barrier(2, timeout=5)
        lock = threading.Lock()
        active, peak, checked = 0, 0, []
        together = threading.Event()

        def compile_one(name: str, cap: int, timeout: float) -> subprocess.CompletedProcess:
            nonlocal active, peak
            with lock:
                active += cap
                peak = max(peak, active)
                checked.append(name)
            try:
                self.assertLessEqual(active, slots.MEMORY)
                if cap < slots.MEMORY:
                    pair.wait()
                    together.set()
                return subprocess.CompletedProcess([], 0, "")
            finally:
                with lock:
                    active -= cap

        modules = self.run_forms(4, compile_one)
        self.assertCountEqual(checked, [f"Forms{i}.lean" for i in range(4)])
        self.assertEqual(modules, [f"Forms{i}" for i in range(4)])
        self.assertEqual(peak, slots.MEMORY)
        self.assertTrue(together.is_set(), "the four controls still ran serially")

    def test_only_memory_exhaustion_retries_with_the_remaining_time(self) -> None:
        attempts = []

        def compile_one(name: str, cap: int, timeout: float) -> subprocess.CompletedProcess:
            if name == "Forms0.lean":
                attempts.append((cap, timeout))
                if cap < slots.MEMORY:
                    return subprocess.CompletedProcess([], 1, "excessive memory consumption")
            return subprocess.CompletedProcess([], 0, "")

        with mock.patch.object(general, "monotonic", side_effect=range(30)):
            self.run_forms(2, compile_one)
        self.assertEqual([m for m, _ in attempts], [slots.MEMORY // 2, slots.MEMORY])
        self.assertLess(attempts[1][1], attempts[0][1])
        attempts.clear()
        self.run_forms(1, compile_one)
        self.assertEqual(attempts, [(slots.MEMORY, 1800)])

    def test_failed_control_still_fails_and_releases_the_slot(self) -> None:
        failed = []

        def refuse(name: str, cap: int, timeout: float) -> subprocess.CompletedProcess:
            if name == "Forms0.lean":
                failed.append(name)
                return subprocess.CompletedProcess([], 1, "bad theorem")
            return subprocess.CompletedProcess([], 0, "")

        with self.assertRaisesRegex(SystemExit, "bad theorem"):
            self.run_forms(4, refuse)
        self.assertEqual(failed, ["Forms0.lean"])


class Assembly(unittest.TestCase):
    TEXT = "theorem step0 : true = true := rfl\n"

    def setUp(self) -> None:
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.share, out = Path(holder.name) / "share", Path(holder.name) / "out"
        self.share.mkdir()
        out.mkdir()
        for suffix, text in (("lean", self.TEXT), ("olean", "checked"), ("log", "")):
            (self.share / f"Step0.{suffix}").write_text(text)
        model = hosted.Assemble.__new__(hosted.Assemble)
        model.dir, model.cpu, model.peak, model.lock, model.failures = out, 0.0, 0.0, threading.Lock(), []
        model.costs, model.over = {}, {}
        piece = dict(seconds=2.0, peak=700.0, olean=hosted.digest(self.share / "Step0.olean"))
        model.shipped = {"Step0": (self.share, piece)}
        self.model = model

    def test_a_recorded_piece_is_taken_with_its_cost(self) -> None:
        self.model.module("Step0", self.TEXT)
        self.assertEqual((self.model.dir / "Step0.olean").read_text(), "checked")
        self.assertEqual((self.model.cpu, self.model.peak), (2.0, 700.0))

    def test_a_piece_that_no_job_checked_is_refused(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "no job checked"):
            self.model.module("Step1", self.TEXT)

    def test_the_failure_of_a_piece_job_is_what_is_said(self) -> None:
        self.model.failures = ["Step1: 1 the kernel said no"]
        with self.assertRaisesRegex(RuntimeError, "the kernel said no"):
            self.model.module("Step1", self.TEXT)

    def test_a_piece_with_another_text_or_olean_is_refused(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "not the one"):
            self.model.module("Step0", self.TEXT.replace("true", "false"))
        (self.share / "Step0.olean").write_text("something else")
        with self.assertRaisesRegex(RuntimeError, "not the one"):
            self.model.module("Step0", self.TEXT)


class Summary(unittest.TestCase):
    COVERED = "coffee_can::hundred_beans"  # safe, with its step properties in `detail`

    def verdict(self, name: str, row: dict[str, str]) -> int:
        with tempfile.TemporaryDirectory() as holder:
            found = Path(holder) / "found"
            result = found / f"f0-result-{hosted.ident(name)}"
            result.mkdir(parents=True)
            with (result / "results.tsv").open("w") as f:
                writer = csv.DictWriter(f, hosted.prove["FIELDS"], delimiter="\t", lineterminator="\n")
                writer.writeheader()
                writer.writerow(row)
            with contextlib.redirect_stdout(io.StringIO()):
                return hosted.summary(name, found, Path(holder) / "out")

    def test_the_row_of_the_ledger_passes(self) -> None:
        self.assertEqual(self.verdict(self.COVERED, hosted.ledger()[self.COVERED]), 0)

    def test_only_a_process_that_reached_the_cap_fails_for_its_memory(self) -> None:
        for peak, code in ((2500, 0), (slots.MEMORY - 1, 0), (slots.MEMORY, 1)):
            with self.subTest(peak=peak):
                self.assertEqual(self.verdict(self.COVERED, dict(hosted.ledger()[self.COVERED], peak_mb=str(peak))), code)

    def test_a_safe_proof_that_covers_something_else_fails(self) -> None:
        row = dict(hosted.ledger()[self.COVERED], detail="-")
        self.assertEqual(self.verdict(self.COVERED, row), 1)

    def test_a_withheld_record_is_a_result_and_a_missing_one_is_not(self) -> None:
        items = ["record:spock/specs/fifo.spock::three_messages", "record:spock/specs/lock.spock::two_procs"]
        for lines, code in (([f"{items[0]}\twithheld\twhy", f"{items[1]}\tverified\t-"], 0), ([f"{items[0]}\twithheld\twhy"], 1)):
            with self.subTest(lines=lines), tempfile.TemporaryDirectory() as holder:
                place = Path(holder) / "found/f0-result-record-0/out"
                place.mkdir(parents=True)
                (place / "records.tsv").write_text("\n".join(["request\tverdict\twhy", *lines]) + "\n")
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(hosted.summary(" ".join(items), place.parents[1], Path(holder) / "out"), code)

    def test_a_safe_proof_without_an_audit_root_fails_with_no_ledger_row(self) -> None:
        name = "ewd998::six"  # of open.tsv
        self.assertNotIn(name, hosted.ledger())
        row = dict(hosted.ledger()[self.COVERED], model="six")
        self.assertEqual(self.verdict(name, row), 0)
        self.assertEqual(self.verdict(name, dict(row, audit_roots="0")), 1)


if __name__ == "__main__":
    unittest.main()
