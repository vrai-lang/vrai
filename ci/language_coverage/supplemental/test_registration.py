"""Offline controls for selection and the pinned supplemental registration report."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import test_milestone as fixtures
import hosted
from supplemental import registration
from validate import ALL, unique


DECLARATIONS = {"setting.inputs", "setting.environment", "setting.log"}
RANK = "setting.rankings"
GRADES = set(fixtures.GRADES.values())
OPT_IN = {*fixtures.PROFILES.values(), *fixtures.FLAGS.values()}
EXPECTED = DECLARATIONS | {RANK} | GRADES | OPT_IN
DEADLOCK = "ci/language_pairs/middle/deadlock.spock"
TRACE = "ci/language_pairs/last/trace_controls.spock"
RUNTIME_INPUTS = (
    "formal/experimental/f0/frontend/v11/controls/action_guards/guard_pair.py",
    "formal/experimental/f0/frontend/v11_rank/justfile",
    "formal/experimental/f0/frontend/cli/check.py",
    "spock/Cargo.lock",
    "formal/Surface/Surface.lean",
)


def git(*args: str) -> str:
    return subprocess.check_output(["git", "--no-replace-objects", *args], text=True).strip()


def matrix(*args: str) -> dict:
    output = StringIO()
    with redirect_stdout(output):
        hosted.supplemental(list(args))
    return json.loads(output.getvalue(), object_pairs_hook=unique)


class Selection(unittest.TestCase):
    def test_select_before_measurement_with_both_models_and_real_producers(self):
        plan = {key: item.describe() for key, item in registration.select().items()}
        self.assertEqual(plan.keys(), EXPECTED)
        self.assertTrue(plan.keys().isdisjoint(ALL))
        self.assertEqual({item["producer"] for item in plan.values()},
                         {"trace", "rank", "grade", "profile", "guard", "pattern"})
        for key, item in plan.items():
            with self.subTest(key=key):
                self.assertTrue(Path(item["collector"]).is_file())
                self.assertTrue(item["validator"].endswith("_packet"))
                self.assertTrue(item["pairs"])
                for good, bad in item["pairs"]:
                    self.assertNotEqual(good, bad)
        for stem, key in (fixtures.GRADES | fixtures.PROFILES).items():
            self.assertEqual(plan[key]["pairs"], ((stem + "_ok", stem + "_bad"),))
        guard = plan[fixtures.FLAGS["guard"]]
        self.assertEqual(guard["profile"], ("experimental-ghost-carriers",))
        self.assertIn("spock_types/experimental-action-guards", guard["features"]["guard_match/gate"])
        self.assertIn("experimental-predicate-patterns", plan[fixtures.FLAGS["pattern"]]["profile"])
        self.assertEqual({k for k, row in plan.items() if "grade_flag" in row}, GRADES)

    def test_only_consumers_of_changed_sources_and_isolation_controls(self):
        for path, keys in (
            ("last/trace_controls.spock", DECLARATIONS),
            ("last/rank_controls.spock", {RANK}),
            ("last/grade_controls.py", GRADES),
            ("first/profile_controls.py", set(fixtures.PROFILES.values())),
            ("flag_profiles/check.py", set(fixtures.FLAGS.values())),
            ("middle/deadlock.spock", {"expect.deadlock"}),
            ("last/expectations.spock", GRADES - {"expect.deadlock"}),
            ("first/explicit_path.spock", {"ExprKind.GenericPath"}),
            ("first/guard_match.spock", OPT_IN),
            ("first/pattern.spock", OPT_IN),
            ("middle/seq_all.spock", set()),
        ):
            with self.subTest(path=path):
                self.assertEqual(registration.select(["ci/language_pairs/" + path]).keys(), keys)
        kernel = "formal/experimental/f0/frontend/v11/controls/ranking_eventually.spock"
        self.assertEqual(registration.select([kernel]).keys(), {RANK})
        for shared in ("supplemental/milestone.py", "version.txt"):
            self.assertEqual(registration.select(["ci/language_coverage/" + shared]).keys(), EXPECTED)
        self.assertEqual(registration.select(["ci/language_coverage/README.md"]), {})
        self.assertEqual(registration.select([]), {})

    def test_external_runtime_changes_select_conservatively(self):
        for path in (*RUNTIME_INPUTS, "formal/experimental/f0/frontend/cli/corpus.py",
                     "spock/crates/spock-cli/src/main.rs", "spock/crates/spock_engine/src/lib.rs"):
            with self.subTest(path=path):
                self.assertEqual(registration.select([path]).keys(), EXPECTED)
                self.assertEqual(registration.select([DEADLOCK, path]).keys(), EXPECTED)
        self.assertEqual(registration.select(["docs/README.md", DEADLOCK]).keys(), {"expect.deadlock"})

    def test_invalid_changed_paths_cannot_silently_drop_collectors(self):
        for path in ("", ".", "..", "/tmp/" + DEADLOCK, "../" + DEADLOCK, "./" + DEADLOCK,
                     "ci//language_pairs", "ci/../spock", "spock/", "ci\\language_pairs",
                     "C:/spock/file.rs", "spock/\0file.rs", "ci/\nfile.py"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "repository-relative"):
                registration.select([RUNTIME_INPUTS[0], path])
        with self.assertRaisesRegex(ValueError, "repository-relative"):
            registration.select(DEADLOCK)

    def test_duplicate_and_live_ids_cannot_be_registered(self):
        for key, error in (("expect.ok", "duplicate registration"), ("setting.hidden", "raw registration overlap"),
                           ("chance.retry", "raw registration overlap"), ("setting.covers", "wrong producer scope")):
            with self.subTest(key=key), patch.dict(registration.milestone.GRADE_LABELS, live=key):
                with self.assertRaisesRegex(ValueError, error):
                    registration.select()

    def test_optimized_cli_refuses_even_before_selection(self):
        for flags, env in [(["-O"], None), (["-OO"], None), ([], dict(os.environ, PYTHONOPTIMIZE="2"))]:
            with self.subTest(flags=flags):
                proc = subprocess.run([sys.executable, "-B", *flags, hosted.__file__,
                                       "experimental-supplemental", "select"],
                                      text=True, capture_output=True, env=env)
                self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                 (1, "", "corpus checks require assertions\n"))


class RegistrationReport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        fixtures.Milestone.setUpClass()

    def setUp(self):
        # Reuse the small hosted selection and six real packet validators.
        # The catalog still has all 455 IDs, including the raw hidden pair.
        f = self.fixture = fixtures.Milestone()
        self.addCleanup(f.doCleanups)
        f.setUp()
        f.repin("rank", revision=fixtures.SHA)
        self.packets = {kind: f.paths(kind) for kind in f.packets}
        self.saved = f.home / "milestone.json"
        self.save_milestone()

    def save_milestone(self):
        self.original = self.fixture.cli(*self.packets)
        self.saved.write_text(json.dumps(self.original))

    def report(self, revision=fixtures.SHA, runner=fixtures.RUNNER):
        return registration.report(self.fixture.home, revision, runner, self.saved, self.packets)

    def grade_checkout(self) -> tuple[str, str]:
        # Real Git history, with only the grade fixtures and the read-only inventory.
        root = Path(self.enterContext(TemporaryDirectory()))
        for path in (Path("spock/crates"), Path("ci/language_coverage")):
            (root / path).parent.mkdir(parents=True)
            (root / path).symlink_to(path.resolve())
        for path in (Path(DEADLOCK), Path("ci/language_pairs/last/expectations.spock")):
            (root / path).parent.mkdir(parents=True)
            shutil.copyfile(path, root / path)
        self.enterContext(chdir(root))
        env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        git("init", "--quiet", "--object-format=sha1")
        git("config", "user.name", "Matrix test")
        git("config", "user.email", "matrix@example.invalid")
        git("add", "ci/language_coverage", "spock", "ci/language_pairs/last")
        git("commit", "-qm", "initial")
        base = git("rev-parse", "HEAD")
        git("add", DEADLOCK)
        git("commit", "-qm", "add deadlock")
        return base, git("rev-parse", "HEAD")

    def reject_matrix(self, reason: str, *args: str) -> None:
        out, error = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(error), self.assertRaises(SystemExit) as failure:
            hosted.supplemental(list(args))
        self.assertEqual((failure.exception.code, out.getvalue()), (2, ""))
        self.assertIn(reason, error.getvalue())

    def test_base_and_explicit_paths_agree_on_mixed_diff_and_no_change(self):
        base, head = self.grade_checkout()
        self.assertEqual(matrix("select", "--base", head), {})
        self.assertEqual(matrix("select", "--base", base), matrix("select", DEADLOCK))
        for path in RUNTIME_INPUTS:
            with self.subTest(path=path):
                before = git("rev-parse", "HEAD")
                dependency = Path(path)
                dependency.parent.mkdir(parents=True, exist_ok=True)
                dependency.write_text("# changed runtime input\n")
                git("add", path)
                git("commit", "-qm", "change runtime input")
                self.assertEqual(matrix("select", "--base", before).keys(), EXPECTED)
        mixed = matrix("select", "--base", base)
        self.assertEqual(mixed.keys(), EXPECTED)
        self.assertEqual(mixed, matrix("select", DEADLOCK, *RUNTIME_INPUTS))

    def test_replacement_ref_cannot_hide_changed_fixture(self):
        base, head = self.grade_checkout()
        git("replace", base, head)
        self.assertEqual(list(matrix("select", "--base", base)), ["expect.deadlock"])

    def test_verify_base_rejects_an_unrelated_revision_with_valid_packets(self):
        base, _ = self.grade_checkout()
        grade = ["--grade", *map(str, self.packets["grade"])]
        self.assertEqual(list(matrix("verify", fixtures.SHA, DEADLOCK, *grade)["registrations"]),
                         ["expect.deadlock"])
        self.reject_matrix("stale checkout revision", "verify", fixtures.SHA, "--base", base, *grade)

    def test_verify_base_rejects_dirty_fixture_even_with_matching_packet(self):
        base, head = self.grade_checkout()
        grade = ["--grade", *map(str, self.packets["grade"])]
        self.fixture.repin("grade", revision=head)
        args = ["verify", head, "--base", base, *grade]
        self.assertEqual(list(matrix(*args)["registrations"]), ["expect.deadlock"])
        source = Path(DEADLOCK)
        source.write_text(source.read_text() + "\n// changed\n")
        self.reject_matrix("wrong side or source", "verify", head, DEADLOCK, *grade)
        pair = self.fixture.packets["grade"]["pairs"]["live"]
        pair["sha256"] = pair["files"][DEADLOCK] = fixtures.digest(source)
        self.fixture.save("grade")
        self.reject_matrix("dirty checkout", *args)

    def test_symlinked_checkout_cannot_contain_exports(self):
        checkout = self.fixture.home / "checkout"
        checkout.mkdir()
        alias = self.fixture.home / "alias"
        alias.symlink_to(checkout, target_is_directory=True)
        with (chdir(checkout), patch.object(Path, "cwd", return_value=alias),
              patch.dict(os.environ, GITHUB_SHA=fixtures.SHA),
              patch.object(subprocess, "run", side_effect=ValueError("unexpected build")),
              self.assertRaisesRegex(ValueError, "outside the checkout")):
            registration.collect(registration.select([DEADLOCK]), fixtures.SHA, alias / "exports")
        self.assertFalse((alias / "exports").exists())

    def cli(self, *extra):
        args = [registration.__file__, "report", str(self.fixture.home), fixtures.SHA, fixtures.RUNNER,
                str(self.saved)]
        for kind, paths in self.packets.items():
            args.extend(["--" + kind, *map(str, paths)])
        with patch.object(sys, "argv", [*args, *extra]):
            registration.main()

    def run_matrix(self, *changed):
        # Simulate external Git, build, tool hashes and producer processes.
        # Exercise hosted selection, packet I/O, real validators and binding for every side.
        f = self.fixture
        tools = f.pins["trace"]["tools"]
        for kind in ("grade", "rank", "profile"):
            f.repin(kind, tools=tools)

        def process(command, **kwargs):
            if command[0] == "git":
                if command[-2:] == ["rev-parse", "HEAD"]:
                    return subprocess.CompletedProcess(command, 0, fixtures.SHA + "\n")
                self.assertEqual(command[-2:], ["status", "--porcelain"])
                return subprocess.CompletedProcess(command, 0, b"")
            if command[0] == "just":
                self.assertEqual(list(map(str, command[1:])), ["-f", "ci/language_pairs/last/justfile", "build"])
                return subprocess.CompletedProcess(command, 0)
            self.assertEqual(command[:2], [sys.executable, "-B"])
            script = Path(command[2])
            if script == Path("ci/language_pairs/flag_profiles/check.py"):
                self.assertEqual(command[3:], [fixtures.SHA])
                raw = b"".join(f.paths(k)[0].read_bytes() for k in ("guard", "pattern"))
                pins = "".join(f"PINS {stem} {json.dumps(f.pins[k])}\n"
                               for k, stem in (("guard", "guard_match"), ("pattern", "pattern")))
                return subprocess.CompletedProcess(command, 0, raw, pins.encode())
            kind = script.stem.removesuffix("_controls")
            env = kwargs["env"]
            if kind == "grade":
                self.assertEqual(command[3:], [fixtures.SHA])
            else:
                self.assertEqual(command[3:], [])
                self.assertEqual(env[kind.upper() + "_CONTROLS_JSON"], fixtures.SHA)
            self.assertIn("ci/language_coverage", env["PYTHONPATH"].split(os.pathsep))
            return subprocess.CompletedProcess(command, 0, f.paths(kind)[0].read_bytes())

        dest = f.home / "exports"
        output = StringIO()
        with (patch.dict(os.environ, GITHUB_SHA=fixtures.SHA), patch.object(subprocess, "run", process),
              patch.object(registration, "standard_tools", return_value=tools),
              redirect_stdout(output), redirect_stderr(StringIO())):
            hosted.supplemental(["run", fixtures.SHA, str(dest), *changed])
        result = json.loads(output.getvalue(), object_pairs_hook=unique)
        self.assertEqual({p.name for p in dest.iterdir()},
                         {k + ext for k in result["recorded"] for ext in (".json", ".pins.json")})
        return result

    def test_matrix_dispatches_all_producers_before_using_their_evidence(self):
        self.saved.unlink()
        self.fixture.raw.unlink()
        self.fixture.sidecar.unlink()
        result = self.run_matrix()
        self.assertEqual(result["registrations"].keys(), EXPECTED)
        self.assertIs(result.get("full"), True)
        self.assertEqual(result["selected"], list(registration.select()))
        self.assertEqual(result["recorded"], self.fixture.pins)
        self.assertNotIn("raw_totals", result)
        for key, row in result["registrations"].items():
            with self.subTest(key=key):
                obs = self.original["rows"][key]["supplemental"]
                self.assertEqual(row["witnesses"], obs["pairs"])
                self.assertEqual(row["controls"], obs["controls"])
                self.assertEqual(row["evidence"], obs["evidence"])
                self.assertNotIn("raw", row)

    def test_changed_input_executes_only_its_producer_and_reports_only_its_pair(self):
        result = self.run_matrix(DEADLOCK)
        self.assertEqual(list(result["recorded"]), ["grade"])
        self.assertEqual(list(result["registrations"]), ["expect.deadlock"])
        self.assertIs(result.get("full"), False)
        self.assertEqual(result["selected"], ["expect.deadlock"])
        good, bad = result["registrations"]["expect.deadlock"]["witnesses"][0]
        self.assertEqual([good["model"], bad["model"]], ["live_ok", "live_bad"])
        self.assertEqual([s["test_grade"]["grade"]["matched"] for s in (good, bad)], [False, True])

    def test_verified_subset_is_partial_even_when_all_producers_ran(self):
        chosen = registration.select()
        del chosen["expect.ok"]
        result = registration.validate_selected(chosen, fixtures.SHA, self.packets)
        self.assertEqual(result["recorded"].keys(), self.packets.keys())
        self.assertIs(result.get("full"), False)
        self.assertEqual(result["selected"], list(chosen))
        self.assertEqual(result["registrations"].keys(), chosen.keys())
        row = matrix("verify", fixtures.SHA, DEADLOCK, "--grade", *map(str, self.packets["grade"]))
        self.assertIs(row["full"], False)
        self.assertEqual(row["selected"], ["expect.deadlock"])

    def test_isolation_profiles_are_inseparable_in_api_and_cli(self):
        plan = registration.select()
        checkout = self.fixture.home / "checkout"
        checkout.mkdir()
        for kind, key in fixtures.FLAGS.items():
            with self.subTest(kind=kind, boundary="api"), self.assertRaisesRegex(ValueError, "isolation profile"):
                registration.validate_selected({key: plan[key]}, fixtures.SHA, {kind: self.packets[kind]})
            with (self.subTest(kind=kind, boundary="collect"), chdir(checkout),
                  patch.dict(os.environ, GITHUB_SHA=fixtures.SHA),
                  patch.object(subprocess, "run", side_effect=AssertionError("unexpected build"))):
                dest = self.fixture.home / (kind + "-exports")
                with self.assertRaisesRegex(ValueError, "isolation profile"):
                    registration.collect({key: plan[key]}, fixtures.SHA, dest)
                self.assertFalse(dest.exists())
            with self.subTest(kind=kind, boundary="cli"):
                self.reject_matrix("one packet and pins", "verify", fixtures.SHA,
                                   "ci/language_pairs/flag_profiles/check.py", "--" + kind,
                                   *map(str, self.packets[kind]))

    def test_reject_missing_repeated_or_relabelled_sides_after_repin(self):
        for mutation, reason in (("missing", "missing or unexpected model"), ("repeat", "wrong command"),
                                 ("profile", "wrong envelope"), ("scope", "malformed supplemental collection"),
                                 ("request", "attempt for another request")):
            f = self.fixture
            kind = "rank" if mutation == "scope" else "profile"
            packet = f.packets[kind]
            with self.subTest(mutation=mutation), patch.dict(f.packets, {kind: deepcopy(packet)}):
                cases = f.packets[kind]["cases"]
                if mutation == "missing":
                    del cases["ghost_bad"]
                elif mutation == "repeat":
                    cases["ghost_bad"] = cases["ghost_ok"]
                elif mutation == "profile":
                    cases["ghost_bad"]["answer"][1]["profile"] = ["experimental-ghost-carriers"]
                elif mutation == "scope":
                    cases["decreasing"]["answer"][1]["result"]["status"] = "verified-full"
                else:
                    good, bad = [cases["ghost_" + side]["answer"][1]["result"]["receipt"]
                                 for side in ("ok", "bad")]
                    good["request"], bad["request"] = bad["request"], good["request"]
                f.save(kind)
                source = "last/rank_controls.spock" if kind == "rank" else "first/ghost.spock"
                out, error = StringIO(), StringIO()
                with redirect_stdout(out), redirect_stderr(error), self.assertRaises(SystemExit) as failure:
                    hosted.supplemental(["verify", fixtures.SHA, "ci/language_pairs/" + source,
                                         "--" + kind, *map(str, self.packets[kind])])
                self.assertEqual((failure.exception.code, out.getvalue()), (2, ""))
                self.assertIn(reason, error.getvalue())

    def test_invalid_or_empty_run_cannot_start_a_build_or_write_evidence(self):
        dest = self.fixture.home / "never"
        for revision, changed, reason in (
                ("not-a-commit", [], "expected a full revision"),
                (fixtures.SHA, ["ci/language_pairs/middle/seq_all.spock"], "no supplemental exercises")):
            output, error = StringIO(), StringIO()
            with (self.subTest(revision=revision), redirect_stdout(output), redirect_stderr(error),
                  patch.object(subprocess, "run", side_effect=AssertionError("unexpected process")),
                  self.assertRaises(SystemExit) as failure):
                hosted.supplemental(["run", revision, str(dest), *changed])
            self.assertEqual((failure.exception.code, output.getvalue()), (2, ""))
            self.assertIn(reason, error.getvalue())
            self.assertFalse(dest.exists())

    def test_stale_checkout_cannot_start_the_selected_collector(self):
        dest = self.fixture.home / "stale"
        output, error = StringIO(), StringIO()
        with (patch.dict(os.environ, GITHUB_SHA=fixtures.SHA),
              patch.object(subprocess, "check_output", return_value=fixtures.SHA),
              patch.object(subprocess, "run", side_effect=AssertionError("unexpected build")),
              redirect_stdout(output), redirect_stderr(error), self.assertRaises(SystemExit) as failure):
            hosted.supplemental(["run", "b" * 40, str(dest), "ci/language_pairs/last/rank_controls.spock"])
        self.assertEqual((failure.exception.code, output.getvalue()), (2, ""))
        self.assertIn("stale checkout revision", error.getvalue())
        self.assertFalse(dest.exists())

    def test_selected_validation_rejects_stale_or_mismatched_collections(self):
        chosen = registration.select(["ci/language_pairs/first/guard_match.spock"])
        packets = {kind: self.packets[kind] for kind in ("guard", "pattern", "profile")}
        with self.assertRaisesRegex(ValueError, "stale collection revision"):
            registration.validate_selected(chosen, "b" * 40, packets)
        with self.assertRaisesRegex(ValueError, "per selected producer"):
            registration.validate_selected(chosen, fixtures.SHA, self.packets)
        with self.assertRaisesRegex(ValueError, "expected flag"):
            registration.validate_selected(chosen, fixtures.SHA, packets | {"guard": packets["pattern"]})
        self.fixture.paths("guard")[1].write_text(json.dumps(self.fixture.pins["guard"] | {"sha256": "0" * 64}))
        with self.assertRaisesRegex(ValueError, "wrong raw digest"):
            registration.validate_selected(chosen, fixtures.SHA, packets)

    def test_all_selected_sides_keep_scope_profile_and_raw_totals(self):
        output = StringIO()
        with redirect_stdout(output):
            self.cli()
        report = json.loads(output.getvalue(), object_pairs_hook=unique)
        self.assertEqual(report["raw_totals"], self.original["raw_totals"])
        self.assertEqual(report["raw_totals"]["catalogued"], 455)
        self.assertEqual(report["raw_selected"], self.original["raw_selected"])
        self.assertEqual(report["existing"]["setting.hidden"]["raw"], "checked")
        self.assertEqual(report["existing"]["setting.hidden"]["duty"], "declaration")
        self.assertEqual(report["existing"]["chance.retry"]["raw"], "partial")
        self.assertIn("expect@4", report["existing"]["chance.retry"]["reason"])
        self.assertFalse(any(row["semantic_checked"] for row in report["existing"].values()))
        self.assertEqual(report["recorded"], self.fixture.pins)
        self.assertEqual(report["supplemental_counts"], {
            "declaration only": 3, "projected ranking only": 1, "grade only": 5, "opt-in only": 5})
        rows = report["registrations"]
        self.assertEqual(rows.keys(), EXPECTED)
        requests = set()
        for key, item in rows.items():
            with self.subTest(key=key):
                self.assertEqual(item["raw"], "untested")
                self.assertEqual(item["evidence"], self.original["pending_registrations"]["candidates"][key])
                obs = self.original["rows"][key]["supplemental"]
                self.assertEqual(item["witnesses"], obs["pairs"])
                self.assertEqual(item["controls"], obs["controls"])
                for models, pair in zip(item["pairs"], item["witnesses"], strict=True):
                    self.assertEqual([side["model"] for side in pair], models)
                    good, bad = pair
                    for side in pair:
                        self.assertEqual((side["entry"], side["profile"]), (item["entry"], item["profile"]))
                        self.assertNotIn(side["request"], requests)
                        requests.add(side["request"])
                    if key == RANK:
                        self.assertEqual([s["verdict"] for s in pair], ["verified-projected"] * 2)
                        self.assertTrue(good["projected_rank"]["statement"].endswith(".Certified"))
                        self.assertTrue(bad["projected_rank"]["statement"].endswith(".Failed"))
                    elif key in GRADES:
                        self.assertEqual([s["test_grade"]["grade"]["matched"] for s in pair],
                                         [key == "expect.ok", key != "expect.ok"])
                    else:
                        self.assertEqual([s["verdict"] for s in pair], ["verified-full", "refuted"])
        self.assertEqual(len(requests), 36)

    def test_requires_all_six_producers_once_without_partial_output(self):
        for kind in tuple(self.packets):
            for duplicate in (False, True):
                with self.subTest(kind=kind, duplicate=duplicate), patch.dict(self.packets):
                    extra = ["--" + kind, *map(str, self.packets[kind])] if duplicate else []
                    if not duplicate:
                        del self.packets[kind]
                    output, error = StringIO(), StringIO()
                    with redirect_stdout(output), redirect_stderr(error), self.assertRaises(SystemExit) as failure:
                        self.cli(*extra)
                    self.assertEqual((failure.exception.code, output.getvalue()), (2, ""))
                    self.assertIn("--" + kind, error.getvalue())

    def test_wrong_revision_runner_and_historical_collection(self):
        with self.assertRaisesRegex(ValueError, "stale revision"):
            self.report(revision="c" * 40)
        with self.assertRaisesRegex(ValueError, "wrong runner"):
            self.report(runner="456")
        self.fixture.repin("rank", revision="b" * 40)
        self.save_milestone()
        with self.assertRaisesRegex(ValueError, "match the requested revision"):
            self.report()

    def test_independent_packet_pins_required_even_with_saved_milestone(self):
        for kind, (_, pins) in self.packets.items():
            with self.subTest(kind=kind):
                original = pins.read_bytes()
                pins.write_text(json.dumps(self.fixture.pins[kind] | {"sha256": "0" * 64}))
                with self.assertRaisesRegex(ValueError, "wrong raw digest"):
                    self.report()
                pins.write_bytes(original)
        self.packets["guard"], self.packets["pattern"] = self.packets["pattern"], self.packets["guard"]
        with self.assertRaisesRegex(ValueError, "expected flag"):
            self.report()

    def test_rehashed_swapped_requests_still_need_their_own_audits(self):
        cases = self.fixture.packets["profile"]["cases"]
        good, bad = [cases["ghost_" + side]["answer"][1]["result"]["receipt"] for side in ("ok", "bad")]
        good["request"], bad["request"] = bad["request"], good["request"]
        self.fixture.save("profile")
        with self.assertRaisesRegex(ValueError, "attempt for another request"):
            self.report()

    def test_duplicate_json_id(self):
        text = self.saved.read_text().replace('"setting.inputs":', '"setting.inputs": {}, "setting.inputs":', 1)
        self.saved.write_text(text)
        with self.assertRaisesRegex(ValueError, "duplicate evidence key"):
            self.report()

    def test_saved_rows_cannot_overrule_validated_inputs(self):
        for mutation in ("total", "hidden", "scope", "grade", "retry", "pin", "profile", "missing", "repeat", "swap"):
            data = deepcopy(self.original)
            pair = data["rows"]["setting.inputs"]["supplemental"]["pairs"][0]
            if mutation == "total":
                counts = data["raw_totals"]["raw"]
                counts["checked"] += 1
                counts["untested"] -= 1
            elif mutation == "hidden":
                data["pending_registrations"]["candidates"]["setting.hidden"] = "declaration only"
            elif mutation == "scope":
                data["rows"][RANK]["supplemental"]["evidence"] = "verified-full"
            elif mutation == "grade":
                data["rows"]["expect.invariant"]["semantic_checked"] = True
            elif mutation == "retry":
                data["rows"]["chance.retry"]["raw"] = "checked"
            elif mutation == "pin":
                data["current"]["trace"]["recorded"]["run"] = "d" * 32
            elif mutation == "profile":
                pair[0]["profile"] = ["experimental-predicate-patterns"]
            elif mutation == "missing":
                pair.pop()
            elif mutation == "repeat":
                pair[1] = pair[0]
            else:
                pair[0]["request"], pair[1]["request"] = pair[1]["request"], pair[0]["request"]
            self.saved.write_text(json.dumps(data))
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "saved milestone differs"):
                self.report()

    def reject_request_reuse(self, kind, request, other, reason):
        self.fixture.transplant_request(kind, request, other)
        # Recreate the matching display the old milestone accepted. Exercise both
        # the real join and registration's independent guard on that same display.
        forged = json.loads(json.dumps(self.original).replace(request, other))
        forged["current"][kind]["recorded"] = self.fixture.pins[kind]
        self.saved.write_text(json.dumps(forged))
        with self.assertRaisesRegex(ValueError, "reused request"):
            self.report()
        with (patch.object(registration.milestone, "report", return_value=forged),
              self.assertRaisesRegex(ValueError, reason)):
            self.report()

    def test_request_reuse_across_individually_valid_producers(self):
        request = self.fixture.packets["grade"]["pairs"]["success"]["ok"]["test_grade"]["request"]
        other = self.original["rows"]["ExprKind.GenericPath"]["supplemental"]["pairs"][0][0]["request"]
        self.reject_request_reuse("grade", request, other, "reused request")
        with self.assertRaisesRegex(ValueError, "reused request"):
            registration.validate_selected(registration.select(), fixtures.SHA, self.packets)

    def test_ordered_control_cannot_reuse_a_ranking_request(self):
        request = self.fixture.packets["trace"]["groups"]["inputs"]["requests"]["ordered_inputs"]
        other = self.original["rows"][RANK]["supplemental"]["pairs"][0][0]["request"]
        self.reject_request_reuse("trace", request, other, "reused request")
        with self.assertRaisesRegex(ValueError, "reused request"):
            registration.validate_selected(registration.select(), fixtures.SHA, self.packets)

    def test_repinning_a_zero_request_fails_before_trace_registration(self):
        f = self.fixture
        for group, model in (("hidden", "hidden_ok"), ("hidden", "hidden_bad"), ("inputs", "ordered_inputs")):
            with self.subTest(model=model), patch.dict(f.packets):
                request = f.packets["trace"]["groups"][group]["requests"][model]
                f.transplant_request("trace", request, "0" * 64)
                self.reject_matrix(f"{model}: wrong request", "verify", fixtures.SHA, TRACE,
                                   "--trace", *map(str, self.packets["trace"]))

    def test_leading_zero_hidden_request_preserves_registration_scope(self):
        f = self.fixture
        request = f.packets["trace"]["groups"]["hidden"]["requests"]["hidden_ok"]
        f.transplant_request("trace", request, "0" * 63 + "1")
        trace = matrix("verify", fixtures.SHA, TRACE, "--trace", *map(str, self.packets["trace"]))
        self.assertEqual(trace["recorded"], {"trace": f.pins["trace"]})
        self.assertEqual(trace["registrations"].keys(), DECLARATIONS)
        self.save_milestone()
        full = self.report()
        self.assertEqual(len(full["registrations"]), 14)
        self.assertIn("setting.hidden", full["existing"])
        self.assertNotIn("setting.hidden", full["registrations"])

    def test_hidden_control_cannot_reuse_any_raw_request(self):
        for key, model, side in (("setting.hidden", "hidden_ok", 0), ("chance.retry", "hidden_bad", 1)):
            with self.subTest(key=key), patch.dict(self.fixture.packets):
                request = self.fixture.packets["trace"]["groups"]["hidden"]["requests"][model]
                other = self.original["rows"][key]["pair"][side]["request"]
                self.reject_request_reuse("trace", request, other, "reused hidden request")


if __name__ == "__main__":
    unittest.main()
