"""Accounting tests only. No benchmark timing or Lean execution."""
import unittest

import summary


class Accounting(unittest.TestCase):
    def test_slope_is_per_added_state_and_per_phase(self):
        self.assertEqual(summary.slope_us(100, 0.15, 625, 0.675), 1000)

    def test_reads_a_series_with_a_censored_last_point(self):
        lines = []
        for n in summary.SIZES:
            lines += [f"CAPTURE {n} 20 {n:064x} {n+1:064x}", f"PACKET {n} 17600 {n:064x}",
                      "PHASE decode 240000000"]
            status = "timeout" if n == 10000 else "complete"
            lines.append(f"BENCH {n} Profile {status} 3.0 s 999 KiB")
        result = summary.parse(lines)
        self.assertEqual(result[625, "decode"].seconds, 0.24)
        self.assertEqual(result[625, "Profile"].successful_seconds(), 3.0)
        self.assertIsNone(result[10000, "Profile"].successful_seconds())

    def test_refuses_a_different_packet(self):
        capture = "CAPTURE 100 42 " + "a" * 64 + " " + "b" * 64
        packet = "PACKET 100 3200 " + "c" * 64
        with self.assertRaisesRegex(ValueError, "digest"):
            summary.parse([capture, packet])

    def test_refuses_a_reused_invocation(self):
        nonce = "c" * 64
        with self.assertRaisesRegex(ValueError, "invocation"):
            summary.parse(["CAPTURE 100 42 " + "a" * 64 + " " + nonce,
                           "CAPTURE 625 48 " + "b" * 64 + " " + nonce])

    def test_rejects_incomplete_and_repeated_rows(self):
        with self.assertRaisesRegex(ValueError, "missing"):
            summary.parse([])
        row = "BENCH 100 Profile complete 3.0 s 999 KiB"
        with self.assertRaisesRegex(ValueError, "duplicate"):
            summary.parse(["CAPTURE 100 42 " + "a" * 64 + " " + "b" * 64,
                           "PACKET 100 3200 " + "a" * 64, row, row])

    def test_a_limit_is_never_credited_as_a_time(self):
        obs = summary.Point("memory", 3.0, 7340032)
        self.assertIsNone(obs.successful_seconds())

    def test_rejects_reordered_observations(self):
        lines = [f"CAPTURE {n} 20 {n:064x} {n+1:064x}" for n in summary.SIZES]
        lines += [f"PACKET {n} 17600 {n:064x}" for n in summary.SIZES]
        lines += [f"BENCH {n} Profile complete 3.0 s 999 KiB" for n in summary.SIZES]
        with self.assertRaisesRegex(ValueError, "wrong measurement size"):
            summary.parse(lines)

    def test_requires_packet_before_its_timings(self):
        lines = [f"BENCH {n} Profile complete 3.0 s 999 KiB" for n in summary.SIZES]
        for n in summary.SIZES:
            lines.append(f"CAPTURE {n} 20 {n:064x} {n+1:064x}")
            lines.append(f"PACKET {n} 17600 {n:064x}")
        with self.assertRaisesRegex(ValueError, "wrong measurement size"):
            summary.parse(lines)


if __name__ == "__main__":
    unittest.main()
