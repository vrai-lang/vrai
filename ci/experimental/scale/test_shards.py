"""Coverage, budget and custody invariants for the hosted experiment."""
import re
import tempfile
import unittest
from pathlib import Path

import chunks
import shards
from process_budget import limit
from diagnostics import decoder_record


class Sharding(unittest.TestCase):
    def test_shared_packet_complete_join(self):
        for n in [100, 625, 1000, 2500, 5000, 10000]:
            for workers in [1, 2, 3, 4]:
                plan = shards.generate(n, workers)
                fast = shards.generate(n, workers, True)
                self.assertEqual(fast.pop('Seed'), plan['Seed'].replace('indexedIR%', 'uniqueIR%'))
                self.assertEqual(fast, {k: v for k, v in plan.items() if k != 'Seed'})
                single, reports = chunks.declaration(n, True)
                self.assertEqual(sum(s.count('indexedIR%') for s in plan.values()), 1)
                self.assertIn('indexedIR%', plan['Seed'])
                pieces = [v for k, v in plan.items() if k.startswith('Group')]
                self.assertEqual(len(pieces), min(workers, (n + 63) // 64))
                wanted = re.findall('theorem part.*', single)
                self.assertCountEqual(re.findall('theorem part.*', '\n'.join(pieces)), wanted)
                self.assertEqual(plan['Join'].split('theorem covered')[1],
                                 single.split('theorem covered')[1])
                self.assertEqual(reports, ['covered', 'verified'])

    def test_no_empty_groups_or_unbounded_workers(self):
        for n, k in ((0, 3), (625, 0), (1000, 5)):
            with self.assertRaises(ValueError):
                shards.generate(n, k)

    def test_concurrent_peaks_charge_even_finished_sibling(self):
        mib = 1024
        # Each group fits, their conservative sum including the monitor does not.
        self.assertEqual(limit([3500*mib, 3650*mib], 20*mib, 40), 'memory')
        self.assertIsNone(limit([3000*mib, 3500*mib], 20*mib, 89))
        self.assertEqual(limit([1], 1, 91), 'timeout')

    def test_decoder_timing_requires_both_rejections_on_one_size(self):
        first = 'SPECIALIZED 625 10 duplicate-rejected'
        second = 'UNIQUE 625 300 298 12 rejected'
        good = first + '\n' + second
        self.assertEqual(decoder_record(625, good), good)
        for bad in (first, second, good.replace('625', '100', 1),
                    good.replace('duplicate-rejected', 'accepted')):
            with self.assertRaises(ValueError):
                decoder_record(625, bad)

    def test_missing_or_substituted_proof_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            module = Path(tmp) / 'Seed.olean'
            module.write_bytes(b'fresh')
            saved = shards.fingerprint(module)
            shards.intact({module: saved})
            module.write_bytes(b'other')
            with self.assertRaises(ValueError):
                shards.intact({module: saved})
            module.unlink()
            with self.assertRaises(FileNotFoundError):
                shards.intact({module: saved})


class RowBridge(unittest.TestCase):
    def test_join_keeps_the_executable_equation_for_driver_use(self):
        join = shards.generate(625, 4, True)['Join']
        self.assertIn("CertifiedRun.cover c d.rows = .ok ()", join)
        self.assertIn("CertifiedRun.cover_ok", join)
        self.assertIn("theorem verified", join)

    def test_driver_requires_final_components_and_negative_controls(self):
        good = {k: f"'F0029.Indexed.Sample.{k}' does not depend on any axioms\n"
                for k in ('joined', 'crossedProgram', 'crossedRows')}
        with self.assertRaises(ValueError):
            shards.driver_audit('Attach', good['joined'])
        with self.assertRaises(ValueError):
            shards.driver_audit('Complete', good['joined'])
        shards.driver_audit('Attach', ''.join(good.values()))
        shards.driver_audit('Complete', good['joined'].replace('joined', 'checked'))

    def test_installed_components_are_used_before_the_monolithic_proof(self):
        consumer = Path(__file__).resolve().parents[3] / 'formal/experimental/f0029'
        modules = shards.driver_sources(consumer)
        self.assertIn('def capture : Packet × Model × Result := rustComponents%', modules['Wire'])
        self.assertNotIn('theorem checked', modules['Wire'])
        self.assertEqual(list(modules), list(shards.DRIVER))
        for name, code in modules.items():
            self.assertEqual(re.findall(r'^#print axioms (\w+)$', code, re.M), shards.DRIVER[name])
        with tempfile.TemporaryDirectory() as tmp:
            original = consumer / 'RustSearchKernel.lean'
            (Path(tmp) / original.name).write_bytes(original.read_bytes() + b'\n')
            with self.assertRaisesRegex(ValueError, 'unexpected installed row consumer'):
                shards.driver_sources(Path(tmp))

    def test_shape_requires_separate_uniqueness_and_count_reports(self):
        def report(name: str) -> str:
            return f"'F0029.Indexed.Sample.{name}' does not depend on any axioms\n"
        with self.assertRaises(ValueError):
            shards.driver_audit("Shape", report("shape"))
        with self.assertRaises(ValueError):
            shards.driver_audit("RowCount", report("nonempty"))
        shards.driver_audit("RowCount", report("nonempty") + report("counted"))
        shards.driver_audit("Shape", report("distinct") + report("shape"))

    def test_independent_scan_audits_exact_rows_and_each_source_block(self):
        reports = ["sourceExact", "sourceStarts", "wrongTarget", "missingTarget",
                   "invalidTarget", "extraTarget"]
        def audit(name: str) -> str:
            return f"'F0029.Indexed.Sample.{name}' does not depend on any axioms\n"
        self.assertEqual(shards.DRIVER.get("SourceSeed"), reports)
        for missing in reports:
            with self.assertRaises(ValueError):
                shards.driver_audit("SourceSeed", "".join(audit(k) for k in reports if k != missing))
        for n in (1, 100, 625, 10000):
            modules = shards.source_groups(n)
            groups = [k for k in modules if k.startswith("SourceGroup")]
            self.assertTrue(1 <= len(groups) <= 2)
            proofs = [name for k in groups
                      for name in re.findall(r"^#print axioms (sourcePart\d+)$", modules[k], re.M)]
            self.assertCountEqual(proofs, [f"sourcePart{i}" for i in range((n + 31) // 32)])
            joined = modules["SourceJoin"]
            self.assertCountEqual(re.findall(r"\bsourcePart\d+\b", joined), proofs)
            self.assertCountEqual(re.findall(r"^import (\w+)$", joined, re.M), groups)
