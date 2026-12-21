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
