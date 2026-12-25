"""Tool-free contracts for #607. No installation or corpus execution."""

import unittest

from hosted_plan import SNAPSHOTS, cohorts, plan, schedule
from inventory import InventoryError


class Planning(unittest.TestCase):
    def test_frozen_populations_assigned_exactly_once(self):
        groups = cohorts()
        manifest = plan(groups, 12)
        expected = [(name, i.key) for name, group in groups.items() for i in group.inventory.identities]
        self.assertEqual(len(expected), 558)
        self.assertCountEqual([tuple(key) for shard in manifest["shards"] for key in shard], expected)
        self.assertEqual(len(manifest["shards"]), 12)
        self.assertTrue(all(manifest["shards"]))

    def test_measured_long_runs_are_split_and_excessive_plans_refused(self):
        costs = {("current", str(i)): seconds for i, seconds in enumerate([3000, 10, 2900, 80])}
        self.assertEqual([sum(costs[k] for k in s) for s in schedule(costs, 2)], [3000, 2990])
        for count in [0, 5, 65]:
            with self.assertRaises(InventoryError):
                schedule(costs, count)
        with self.assertRaisesRegex(InventoryError, "increase shard count"):
            schedule({("current", str(i)): 2400 for i in range(4)}, 1)


class Custody(unittest.TestCase):
    def test_no_local_execution(self):
        import os
        from unittest.mock import patch
        import hosted_install

        with patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(InventoryError, "GitHub-hosted Linux"):
                hosted_install.hosted()
        with patch.dict(os.environ, GITHUB_ACTIONS="true", RUNNER_ENVIRONMENT="self-hosted", RUNNER_OS="Linux"):
            with self.assertRaises(InventoryError):
                hosted_install.hosted()

    def test_verified_transit_and_independent_checker_measurement(self):
        import sys
        import tempfile
        from pathlib import Path
        from hosted_install import digest, pack, unpack, verify
        from inventory import canonical

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            root = base / "build"
            checker = root / "checker"
            checker.mkdir(parents=True)
            for name in ("spock", "surface_ast_dump"):
                (root / name).write_bytes(b"fixture")
                (root / name).chmod(0o755)
            revision = "a" * 40
            (root / "build.txt").write_text(revision)
            python = Path(sys.executable).resolve()
            lean = (base / "compiler").resolve()
            lean.write_bytes(b"fixture")
            (checker / "tools").write_text(str(lean))
            (checker / "sources.sha256").write_text("b" * 64)
            hashes = {p.name: digest(p) for p in checker.iterdir()}
            hashes.update({str(p): digest(p) for p in (lean, python)})
            manifest = checker / "manifest.json"
            manifest.write_bytes(canonical({"hashes": hashes, "python": str(python)}))
            (root / "seal").write_text(digest(manifest))
            identity = verify(root, revision, lean)
            archive = base / "transfer.tar"
            pack(root, archive)
            copy = base / "copy"
            unpack(archive, copy, digest(archive))
            self.assertEqual(verify(copy, revision, lean), identity)
            with self.assertRaisesRegex(InventoryError, "archive digest"):
                unpack(archive, base / "bad", "0" * 64)
            with self.assertRaisesRegex(InventoryError, "wrong installation revision"):
                verify(copy, "b" * 40, lean)
            (copy / "spock").write_bytes(b"other")
            self.assertNotEqual(verify(copy, revision, lean), identity)
            lean.write_bytes(b"changed")
            with self.assertRaisesRegex(InventoryError, "checker file set or digest"):
                verify(copy, revision, lean)


def example():
    from hosted_plan import HERE
    from inventory import load
    from test_strict import ENTRY, MODEL, fixture, PINS

    setup = fixture("safe")[0]["evidence"]["identity"]["certification"]
    inv = load(HERE / "snapshots/current.json")
    identity = next(i for i in inv.identities if (i.entry, i.model) == (ENTRY, MODEL))
    return identity, {"pins": PINS, "build_txt_sha256": setup["toolchain"]}


def attempt(identity, path, fixture_name="safe"):
    from test_strict import fixture
    from hosted_shard import LIMITS, commands
    from inventory import canonical, sha256

    envelope, code = fixture(fixture_name)
    data = canonical(envelope if path == "strict" else envelope["engine"]["report"])
    return {"command": commands(identity)[path], "limit_s": LIMITS[path], "exit": code,
            "timed_out": False, "wall_s": 3, "peak_bytes": 123, "stdout": data.decode(),
            "stdout_sha256": sha256(data), "stderr": "", "stderr_sha256": sha256(b"")}


class Evidence(unittest.TestCase):
    def test_imported_subject_includes_byte_span_and_verified_module_contents(self):
        from hosted_shard import subject
        from inventory import canonical, git, sha256

        current = cohorts()["current"].inventory
        identity = next(i for i in current.identities if i.entry == "specs/increment_racy.spock")
        entry, target = "increment_racy.spock", "increment_abstract.spock"
        files = {name: git("show", f"{current.revision}:spock/specs/{name}").decode()
                 for name in [entry, target]}
        span = files[entry].encode().index(b"use increment_abstract;")
        edges = [[entry, span, span + len(b"use increment_abstract;"), target, None]]
        self.assertEqual(subject(identity, current.revision),
                         (entry, sorted(files), sha256(canonical([entry, files, edges]))))

    def test_rehashed_wrong_subject_is_never_certified(self):
        import json
        from hosted_shard import replay
        from inventory import canonical, sha256
        from rows import Outcome

        identity, build = example()
        for field in ("graph", "entry", "files"):
            with self.subTest(field=field):
                a = attempt(identity, "strict")
                obj = json.loads(a["stdout"])
                subject = obj["evidence"]["identity"]
                if field == "graph":
                    subject["graph"] = "0" * 64
                elif field == "entry":
                    subject["model"]["entry"] = "other/lost_update.spock"
                else:
                    obj["files"] = []
                data = canonical(obj)
                a.update(stdout=data.decode(), stdout_sha256=sha256(data))
                result = replay(identity, "strict", a, build, SNAPSHOTS["current"][0])
                self.assertIsNone(result.verdict)
                self.assertEqual(result.outcome, Outcome.VERIFIER_FAILURE)

    def test_safe_fixture_replays_against_both_installed_paths(self):
        from hosted_shard import replay
        from rows import Verdict

        identity, build = example()
        for path in ["strict", "rust"]:
            a = attempt(identity, path)
            self.assertEqual(replay(identity, path, a, build, SNAPSHOTS["current"][0]).verdict, Verdict.SAFE)
            for change in [dict(peak_bytes=-1), dict(wall_s=float("nan")), dict(exit=None),
                           dict(command=[]), dict(stderr="other"), dict(stdout="other")]:
                with self.assertRaises(InventoryError):
                    replay(identity, path, dict(a, **change), build, SNAPSHOTS["current"][0])
        with self.assertRaisesRegex(InventoryError, "toolchain"):
            replay(identity, "strict", attempt(identity, "strict"), dict(build, build_txt_sha256="x"),
                   SNAPSHOTS["current"][0])

    def test_sanitized_streams_or_no_publication(self):
        from hosted_shard import sanitize
        from pathlib import Path
        from unittest.mock import patch
        import os

        work = Path("/home/runner/work/_temp/strict")
        self.assertEqual(sanitize(f"{work}/x /tmp/abc/a.lean", work), "$WORK/x $TMP/a.lean")
        for home in ["/home/runner", "/Users/person"]:
            with self.subTest(home=home), patch.dict(os.environ, HOME=home):
                for unsafe in ["/Users/person/x", "/home/runner/other", "password=fixture", "Bearer fixture"]:
                    with self.assertRaisesRegex(InventoryError, "unsafe evidence"):
                        sanitize(unsafe, work)


class Reporting(unittest.TestCase):
    def test_failed_and_ambiguous_rust_are_invalid_evidence_without_agreement(self):
        from hosted_report import reconcile, summary
        from inventory import sha256
        from rows import Outcome

        row = self.parts[0]["rows"][0]
        original = row["rust"]
        other = attempt(example()[0], "rust", "violation")["stdout"].replace("two_procs", "one_proc")
        for code, output in [(150, original["stdout"]), (-9, original["stdout"]),
                             (0, other + "\n" + original["stdout"]), (0, original["stdout"] + "\n" + other),
                             (0, original["stdout"] + "\n" + original["stdout"]), (0, ""), (150, ""),
                             (0, original["stdout"].replace('"kind":"ok"', '"kind":"invariant","kind":"ok"'))]:
            with self.subTest(exit=code, length=len(output)):
                row["rust"] = dict(original, exit=code, stdout=output, stdout_sha256=sha256(output.encode()))
                current = reconcile(self.build, "expected", self.groups, self.parts)["current"]
                self.assertIsNone(current[self.key]["disagreement"])
                self.assertEqual(current[self.key]["rust"]["outcome"], Outcome.VERIFIER_FAILURE)
                self.assertEqual(summary(current)["rust_invalid_evidence"], [self.key])

    def setUp(self):
        from hosted_plan import Cohort
        from inventory import Inventory
        from rows import Row, RunPath, Outcome

        identity, install = example()
        self.key = identity.key
        self.parts, self.groups = {}, {}
        layout = []
        for slot, name in enumerate(("current", "pinned")):
            inv = Inventory(name, SNAPSHOTS[name][0], "", (), (identity,))
            old = Row(name, inv.revision, inv.digest(), self.key, identity.source_sha256, RunPath.CERTIFIED_RUN,
                      Outcome.UNSUPPORTED, None, None, {}, (), "refused")
            self.groups[name] = Cohort(inv, inv.digest(), {self.key: old}, "abc")
            layout.append([[name, self.key]])
            self.parts[slot] = {"slot": slot, "receipt": "expected",
                                "rows": [{"snapshot": name, "identity": self.key, "source": identity.source_sha256,
                                          "strict": attempt(identity, "strict"), "rust": attempt(identity, "rust")}]}
        self.build = {"installation": install, "plan": {"shards": layout, "inventories": {"current": {}, "pinned": {}}},
                      "session": {"revision": "a" * 40}, "cold": {"wall_s": 120, "peak_bytes": 1000}}

    def test_replay_is_repeatable_and_keeps_same_named_identities_separate(self):
        from hosted_report import report, save
        from pathlib import Path
        import json
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            evidence = base / "evidence"
            evidence.mkdir()
            save(evidence / "receipt.json", self.build)
            save(evidence / "shard-0.json", self.parts[0])
            with self.assertRaisesRegex(InventoryError, "missing"):
                report(self.build, "expected", evidence, base / "invalid", self.groups)
            self.assertFalse((base / "invalid").exists())
            save(evidence / "shard-1.json", self.parts[1])
            for output in [base / "one", base / "two"]:
                report(self.build, "expected", evidence, output, self.groups)
                for name in self.groups:
                    data = json.loads((output / f"{name}.json").read_text())
                    self.assertEqual(data["snapshot"], name)
                    self.assertEqual(data["summary"]["gains"], [self.key])
                    self.assertEqual(data["summary"]["warm"]["strict"], {"wall_s": 3, "peak_bytes": 123})
                    self.assertEqual(data["summary"]["outcomes"]["certified_safety"], 1)
            for path in (base / "one").iterdir():
                self.assertEqual(path.read_bytes(), (base / "two" / path.name).read_bytes())

    def test_incomplete_duplicate_stale_and_cross_snapshot_results_are_invalid(self):
        from hosted_report import reconcile

        first = self.parts[0]
        for wrong in [{}, {**self.parts, 2: first}, {0: self.parts[1], 1: first},
                      *[{**self.parts, 0: dict(first, **mutation)} for mutation in
                        [dict(receipt="stale"), dict(rows=[]), dict(rows=first["rows"] * 2),
                         dict(rows=self.parts[1]["rows"]), dict(rows=[dict(first["rows"][0], source="wrong")])]]]:
            with self.assertRaises(InventoryError):
                reconcile(self.build, "expected", self.groups, wrong)

    def test_regressions_disagreements_and_missing_results_are_distinct(self):
        from dataclasses import replace
        from hosted_report import compare, classification
        from hosted_shard import Answer
        from rows import Outcome, Verdict

        safe = Answer(Outcome.ENGINE_CERTIFICATE, Verdict.SAFE, None, {}, "")
        old = replace(self.groups["current"].baseline[self.key], outcome=safe.outcome, verdict=safe.verdict)
        fail = replace(safe, verdict=Verdict.VIOLATION, failing="bad")
        self.assertEqual(classification(fail), "certified_violation")
        self.assertTrue(compare(old, fail, safe)["disagreement"])
        for outcome, label in [(Outcome.UNSUPPORTED, "unsupported"), (Outcome.LOAD_FAILURE, "load_failure"),
                               (Outcome.OPEN_OBLIGATION, "inconclusive"), (Outcome.UNAVAILABLE, "evidence_failure"),
                               (Outcome.VERIFIER_FAILURE, "evidence_failure"),
                               (Outcome.RESOURCE_EXHAUSTED, "resource_exhaustion")]:
            stop = Answer(outcome, None, None, {}, "")
            result = compare(old, stop, safe)
            self.assertEqual(result["class"], label)
            self.assertEqual(result["change"], "regression")
            self.assertIsNone(result["disagreement"])
            self.assertTrue(result["strict_missing"])
            self.assertTrue(compare(old, safe, stop)["rust_missing"])

    def test_damaged_installation_cannot_pass_as_measured_low_coverage(self):
        from hosted_report import reconcile, summary

        self.parts[0]["rows"][0]["strict"] = attempt(example()[0], "strict", "damaged")
        results = reconcile(self.build, "expected", self.groups, self.parts)
        current = summary(results["current"])
        self.assertEqual(current["outcomes"]["evidence_failure"], 1)
        self.assertEqual(current.get("installation_failures", []), [self.key])
        self.assertEqual(summary(results["pinned"])["installation_failures"], [])


class HostedWorkflow(unittest.TestCase):
    def test_setup_is_immutable_and_aggregate_checks_build_before_download(self):
        from inventory import ROOT
        import re

        workflow = (ROOT / ".github/workflows/strict-acceptance.yml").read_text()
        lean = (ROOT / ".github/actions/lean/action.yml").read_text()
        scan = (ROOT / ".github/workflows/cache-log-scan.yml").read_text()
        for action in re.findall(r"uses: ([^\s]+)", workflow + lean + scan):
            if not action.startswith("./"):
                with self.subTest(action=action):
                    self.assertRegex(action, r"@[0-9a-f]{40}$")
        self.assertIn('bash "$GITHUB_ACTION_PATH/install-elan.sh"', lean)
        installer = (ROOT / ".github/actions/lean/install-elan.sh").read_text()
        self.assertRegex(installer, r"leanprover/elan/[a-f0-9]{40}/elan-init.sh")
        self.assertRegex(installer, r"(?m)^set -euo pipefail$")
        self.assertRegex(installer, r'echo "[0-9a-f]{64}  \$bootstrap" \| shasum -a 256 -c -\nsh "\$bootstrap"')
        aggregate = workflow.split("  aggregate:\n", 1)[1]
        self.assertLess(aggregate.index("hosted-require-build"), aggregate.index("actions/download-artifact"))

    def test_production_module_roots_trigger_hosted_acceptance(self):
        from inventory import ROOT
        import json
        import subprocess

        workflow = ROOT / ".github/workflows/strict-acceptance.yml"
        doc = json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e",
                          "puts JSON.generate(YAML.safe_load(File.read(ARGV.first)))", str(workflow)]))
        events = doc.get("on", doc.get("true"))
        self.assertIn("push", events)
        self.assertIn("schedule", events)
        self.assertIn("workflow_dispatch", events)
        self.assertNotIn("pull_request", events)
        filter_step = next(s for s in doc["jobs"]["changes"]["steps"] if s.get("id") == "filter")
        script = filter_step["run"]
        stage = ROOT / "formal/experimental/f0029"
        modules = (stage / "rust-search.modules").read_text().split() + (stage / "rust-proof.modules").read_text().split()
        roots = {m.split(".")[0] for m in modules if "." in m and not m.startswith("CertifiedRun.")}
        roots.update(["experimental", "TypedTLA"])
        uncovered = sorted(root for root in roots if f"formal/{root}" not in script)
        self.assertEqual(uncovered, [], "installed checker sources outside trigger")
        self.assertIn(":(exclude)formal/experimental/f0", script)
        self.assertIn(":(exclude)spock/crates/spock/src/source_certificate.rs", script)
        for name in ["build", "verify", "aggregate"]:
            job = doc["jobs"][name]
            self.assertEqual(job["runs-on"], "ubuntu-24.04")
            self.assertLessEqual(job["timeout-minutes"], 210)
        self.assertEqual(doc["jobs"]["aggregate"]["if"], "always() && needs.changes.outputs.run == 'true'")
        self.assertEqual(set(doc["jobs"]["aggregate"]["needs"]), {"changes", "build", "verify"})


class Transport(unittest.TestCase):
    def test_archive_names_bind_timing_and_attempt_metadata(self):
        from hosted_report import gather
        from inventory import sha256
        from pathlib import Path
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            incoming = root / "incoming"
            evidence = root / "evidence"
            evidence.mkdir()
            data = b'{"slot":0,"rows":[{"wall_s":22}]}'
            folder = incoming / ("strict-2-shard-0-" + sha256(data))
            folder.mkdir(parents=True)
            path = folder / "shard-0.json"
            path.write_bytes(data.replace(b"22", b"25"))
            with self.assertRaisesRegex(InventoryError, "shard digest"):
                gather(incoming, evidence, "2")
            path.write_bytes(data)
            with self.assertRaises(InventoryError):
                gather(incoming, evidence, "3")
            gather(incoming, evidence, "2")
            self.assertEqual((evidence / path.name).read_bytes(), data)
            with self.assertRaisesRegex(InventoryError, "duplicate"):
                gather(incoming, evidence, "2")
