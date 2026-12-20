import unittest
from measure import ROUNDS, order, stats


class Pairs(unittest.TestCase):
    def test_balanced_and_paired(self):
        samples = []
        for i in range(ROUNDS):
            times = dict(control=100 + i, treatment=100 + i + (3 if i % 3 else -4),
                         a=100, a2=101 + i)
            samples.append({k: dict(ms=times[k]) for k in order(i)})
        for key in samples[0]:
            self.assertEqual(sum(next(iter(s)) == key for s in samples), ROUNDS // 4)
        result = stats(samples, "ms")
        self.assertEqual((result["delta"], result["mad"], result["noise"]), (3, 0, 22))
        with self.assertRaises(ValueError):
            stats(samples[:-1], "ms")
        samples[0]["control"]["ms"] = 0
        with self.assertRaises(ValueError):
            stats(samples, "ms")
