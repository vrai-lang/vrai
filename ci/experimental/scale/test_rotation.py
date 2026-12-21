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
