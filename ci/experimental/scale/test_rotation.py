"""External oracle for the Boolean test input, outside certification."""
from pathlib import Path
import re
import unittest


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
        for n in (2, 32, 33, 625):
            modules = rotation.core_groups(n)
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
            ("corePart0", "CoreGroup0"), ("corePart1", "CoreGroup0")]]
        pairs.append(("F0029.RustSearch.Kernel.established", "B0V1Kernel"))
        require_used(33, pairs)
        for i, (name, _) in enumerate(pairs):
            other = pairs[:i] + pairs[i+1:]
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "absent"):
                    require_used(33, other)
                with self.assertRaisesRegex(ValueError, "absent"):
                    require_used(33, other + [(name, "Wire")])
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    require_used(33, pairs + [(name, "Wire")])

    def test_concurrent_stages_charge_no_more_than_three_workers(self):
        from chunk_plan import phases
        from issue import dynamic
        for n in (2, 33, 625):
            groups = phases(list(dynamic(n)))
            self.assertLessEqual(max(map(len, groups)), 3)
            self.assertIn(["CoreBind"], groups)
            self.assertFalse(any("Mapping" in g and "CorePlan" in g for g in groups))
