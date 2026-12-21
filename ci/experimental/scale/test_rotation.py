"""External oracle for the Boolean test input, outside certification."""
from itertools import product
from pathlib import Path
import re
import unittest
import sys


class Rotation(unittest.TestCase):
    def test_rotation_observes_one_transient_and_a_624_state_cycle(self):
        fixture = Path(__file__).with_name("rotation.spock")
        self.assertTrue(fixture.is_file(), "rotation must be a retained surface model")
        code = fixture.read_text()
        fields = re.findall(r"(\w+): Bool,", code)
        start = dict(re.findall(r"(\w+): (true|false),", code.split("action advance")[0]))
        step = dict(re.findall(r"(\w+): (self\.\w+|true),", code.split("action advance")[1]))
        self.assertEqual(len(fields), 33)
        self.assertEqual(list(start), fields)
        self.assertEqual(list(step), fields)
        seen = {}
        row = {k: start[k] == "true" for k in fields}
        for t in range(626):
            key = tuple(row.values())
            if t == 625:
                self.assertEqual(seen.get(key), 1)
                break
            self.assertNotIn(key, seen)
            seen[key] = t
            self.assertEqual(row["started"], t != 0)
            for name, size in [("a", 3), ("b", 13), ("c", 16)]:
                self.assertEqual([i for i in range(size) if row[name + str(i)]], [t % size])
            row = {k: expr == "true" or row[expr[5:]] for k, expr in step.items()}
        self.assertEqual(len(seen), 625)


class Provider(unittest.TestCase):
    def test_build_rejects_a_checkout_and_stale_archive_before_editing(self):
        import column_build
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as name:
            root = Path(name)
            folder = root / "repo/formal/experimental/f0029"
            folder.mkdir(parents=True)
            marker = root / "repo/.git"
            marker.touch()
            reader = folder / "B0Source.lean"
            reader.write_text("unrelated")
            with self.assertRaisesRegex(ValueError, "disposable archive"):
                column_build.specialize(root)
            marker.unlink()
            with self.assertRaisesRegex(ValueError, "unexpected frozen"):
                column_build.specialize(root)
            self.assertEqual(reader.read_text(), "unrelated")

    def test_gate_audit_cannot_substitute_a_component(self):
        import chunks
        verified = "'F0029.RustSearch.Run.verified' depends on axioms: [propext, Quot.sound]"
        with self.assertRaisesRegex(ValueError, "missing"):
            chunks.audit(verified.replace("Run.verified", "Kernel.established"), ["verified"],
                         "F0029.RustSearch.Run")
        chunks.audit(verified, ["verified"], "F0029.RustSearch.Run")

    def test_import_check_rejects_unplanned_edges_and_module_shadowing(self):
        import rotation
        base = {"B0V1Kernel": ["B0V1Packet"], "B0V1Packet": [],
                "RustSearchVerify": ["B0V1Kernel"]}
        fresh = {"Wire": "import B0V1Packet\n", "B0V1Kernel": "import Wire\n"}
        self.assertEqual(rotation.extended(base, fresh), {
            **base, "Wire": ["B0V1Packet"], "B0V1Kernel": ["Wire"]})
        for substitute in ("RustSearch", "Pipeline.Surface.Tr", "Pipeline.Surface.Verify.Test"):
            with self.assertRaises(ValueError):
                rotation.extended(base, {**fresh, "Wire": f"import {substitute}\n"})
        with self.assertRaises(ValueError):
            rotation.extended(base, {**fresh, "B0V1Packet": ""})
        with self.assertRaises(ValueError):
            rotation.extended(base, {**fresh, "Wire": ""})

    def test_wide_state_schedule_keeps_the_partial_final_block(self):
        import shards
        proof = shards.generate(625, 2, True, width=16)
        self.assertIn("uniqueIR% 16", proof["Seed"])
        self.assertEqual(len(re.findall(r"\bpart\d+\b", proof["Join"])), 40)
        self.assertIn("part39 : piece d 39", proof["Group1"])
        with self.assertRaises(ValueError):
            shards.generate(625, 2, True, width=0)

class CoreBlocks(unittest.TestCase):
    def test_final_partial_core_block_and_no_unchecked_suffix(self):
        import rotation
        for n, workers in product((2, 32, 33, 625), (1, 2)):
            modules = rotation.core_groups(n, workers=workers)
            rows = []
            for name, proof in modules.items():
                if name != "CoreJoin":
                    for part, first, width in re.findall(
                            r"theorem (corePart\d+) : Certificate.block planCore.1 table (\d+) (\d+)", proof):
                        self.assertIn(" " + part + " ", modules["CoreJoin"])
                        rows.extend(range(int(first), int(first) + int(width)))
            self.assertEqual(sorted(rows), list(range(n)))
            self.assertIn(f"table.toList.drop {n} = []", modules["CoreJoin"])


class Issuance(unittest.TestCase):
    def test_issued_theorem_needs_each_ragged_last_block_and_its_exact_owner(self):
        from issue import require_used
        prefix = "F0029.Indexed.Sample."
        pairs = [(prefix + name, owner) for name, owner in [
            ("joined", "Attach"), ("accepted", "Join"), ("independent", "Independent"),
            ("translated", "Translated"), ("sourceAll", "SourceJoin"), ("coreAll", "CoreJoin"),
            ("part0", "Group0"), ("part1", "Group1"), ("part2", "Group0"),
            ("sourcePart0", "SourceGroup0"), ("sourcePart1", "SourceGroup1"),
            ("corePart0", "CoreGroup0"), ("corePart1", "CoreGroup1"),
            ("exactColumns", "ColumnPlan")]]
        pairs.extend([("F0029.SourceColumns.piece", "SourceColumns"),
                      ("F0029.B0.source_agrees", "ScaleAgreement"),
                      ("F0029.B0.diagnose_iff", "ScaleAgreement")])
        pairs.append(("F0029.RustSearch.Kernel.established", "B0V1Kernel"))
        pairs.append(("F0029.RustSearch.Kernel.proposedPacket", "Wire"))
        pairs.append(("F0029.RustSearch.Kernel.checked", "Ordinary"))
        require_used(33, pairs)
        for i, (name, _) in enumerate(pairs):
            other = pairs[:i] + pairs[i+1:]
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "absent"):
                    require_used(33, other)
                with self.assertRaisesRegex(ValueError, "absent"):
                    require_used(33, other + [(name, "Unrelated")])
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    require_used(33, pairs + [(name, "Wire")])

    def test_source_branch_has_no_acceptance_or_ir_join_dependency(self):
        from graphlib import TopologicalSorter
        from issue import dynamic, schedule
        scale = Path(__file__).resolve().parents[3] / "formal/experimental/scale"
        shared = {}
        for f in ("driver/PacketInput", "driver/RowCount", "driver/SourceSeed", "driver/Shape",
                  "driver/Attach", "driver/Independent", "b0/Mapping", "b0/CorePlan",
                  "b0/CoreBind", "b0/Loaded", "b0/ColumnPlan", "b0/Translated", "b0/B0V1Kernel"):
            shared[Path(f).stem] = (scale / (f + ".lean")).read_text()
        shared.update(Wire="", Ordinary="import Wire", RustSearchVerify="import B0V1Kernel",
                      B0V1Audit="import RustSearchVerify")
        for n in (2, 17, 33, 625):
            proof = {**shared, **dynamic(n)}
            batches = schedule(proof)
            prior = set()
            for batch in batches:
                self.assertLessEqual(len(batch), 3)
                edges = {}
                for lane in batch:
                    for i, name in enumerate(lane):
                        deps = set(re.findall(r"^import (\w+)$", proof[name], re.M)) & proof.keys()
                        edges[name] = (deps - prior) | set(lane[:i])
                order = list(TopologicalSorter(edges).static_order())
                self.assertCountEqual(order, edges.keys())
                if "SourceGroup0" in order:
                    ancestors = {"SourceGroup0"}
                    for key in reversed(order):
                        if key in ancestors:
                            ancestors.update(edges[key])
                    self.assertTrue({"Mapping", "SourceSeed", "ColumnPlan"} <= ancestors)
                    if n > 16:
                        self.assertFalse(any("Group0" in lane and "Group1" in lane for lane in batch))
                    self.assertFalse({"Ordinary", "Join", "Attach"} & (ancestors | prior))
                prior.update(order)
            self.assertEqual(prior, proof.keys())
            with self.assertRaisesRegex(ValueError, "missing"):
                schedule({k: v for k, v in proof.items() if k != "Ordinary"})

    @unittest.skipUnless(sys.platform == "linux", "Linux /proc and KiB high-water accounting")
    def test_lanes_must_wait_for_prerequisites_and_cannot_issue_after_a_failed_worker(self):
        from contextlib import chdir, redirect_stdout
        from io import StringIO
        from tempfile import TemporaryDirectory
        import time
        from process_budget import Budget

        # Use a short-lived executable to exercise real spawn, wait and teardown
        # without running a checker. Deliberate invalid order if the edge is lost.
        for fail in ("0", "17"):
            with self.subTest(fail=fail), TemporaryDirectory() as wd, chdir(wd):
                child = Path(wd).resolve() / "worker"
                child.write_text(
                    "#!/bin/sh\nfor name do :; done\ncase $name in\n"
                    f"Wire.lean) : > quoted; exit {fail};;\n"
                    "Ordinary.lean) test -e quoted && : > ordinary;;\n"
                    "Source.lean) test -e quoted && : > source;;\n"
                    "Gate.lean) test -e source && test -e ordinary && : > verified;;\n"
                    "esac\n")
                child.chmod(0o700)
                b = Budget(time.monotonic(), str(child), wd)
                done = []
                edges = {"Source": ["Wire"], "Ordinary": ["Wire"], "Gate": ["Source", "Ordinary"]}
                def run():
                    b.tracks("test", [["Source", "Gate"], ["Wire", "Ordinary"]],
                             edges, after=done.append)
                with redirect_stdout(StringIO()):
                    if fail == "0":
                        run()
                        self.assertEqual((done[0], done[-1]), ("Wire", "Gate"))
                        self.assertTrue(Path("verified").exists())
                    else:
                        with self.assertRaisesRegex(ValueError, "Wire exit 17"):
                            run()
                        self.assertFalse(done)
                        self.assertFalse(Path("verified").exists())


class Costs(unittest.TestCase):
    def test_missing_duplicate_and_reordered_measurements_do_not_count(self):
        from tempfile import TemporaryDirectory
        import row_costs
        expected = ["step", "full"]
        with TemporaryDirectory() as folder:
            path = Path(folder) / "clock"
            for trace in ("step 1\nfull 3", "step 1\nstep 2\nfull 3\nend 5",
                          "full 1\nstep 2\nend 5", "step 3\nfull 2\nend 5"):
                path.write_text(trace)
                with self.assertRaises(ValueError):
                    row_costs.samples(path, expected)
            path.write_text("step 1\nfull 3\nend 5\n")
            self.assertEqual(row_costs.samples(path, expected), [("step", 2), ("full", 2)])
