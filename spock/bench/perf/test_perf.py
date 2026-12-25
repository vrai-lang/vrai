"""python3 -m unittest bench/perf/test_perf.py"""
import argparse
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(__file__))
import perf  # noqa: E402


def run(wall, rss, answer="a"):
    return {"failed": False, "consistent": True, "answer": answer, "wall": wall, "rss_mb": rss}


def args(gate=None):
    return argparse.Namespace(max_time=0.15, min_seconds=0.25, max_rss=0.10, min_mb=16,
                              max_geomean_time=0.05, gate=gate)


POINT = {"model": "m", "workers": 1, "engines": {
    "reference": run(10.0, 100.0),
    "head": run(10.0, 100.0),
    "unpacked": run(10.0, 400.0),
}}


class Compare(unittest.TestCase):
    def test_every_engine_is_gated_by_default(self):
        self.assertEqual(len(perf.compare([POINT], "reference", args())), 1)

    def test_an_ungated_engine_is_measured_but_not_gated(self):
        self.assertEqual(perf.compare([POINT], "reference", args(["head"])), [])

    def test_an_ungated_engine_must_still_answer_the_same(self):
        point = {**POINT, "engines": {**POINT["engines"], "unpacked": run(10, 100, "b")}}
        self.assertEqual(len(perf.compare([point], "reference", args(["head"]))), 1)


    def test_no_engine_is_gated_when_the_gate_is_empty(self):
        self.assertEqual(perf.compare([POINT], "reference", args([])), [])

    def test_small_slowdowns_that_add_up_fail_the_geomean(self):
        points = [{"model": f"m{i}", "workers": 1,
                   "engines": {"reference": run(10.0, 100.0), "head": run(10.8, 100.0)}}
                  for i in range(4)]
        problems = perf.compare(points, "reference", args(["head"]))
        self.assertEqual(len(problems), 1)
        self.assertIn("geomean +8.0%", problems[0])

    def test_the_geomean_skips_runs_too_short_to_time(self):
        point = {"model": "m", "workers": 1,
                 "engines": {"reference": run(0.1, 100.0), "head": run(0.2, 100.0)}}
        self.assertEqual(perf.compare([point], "reference", args(["head"])), [])


class Confirm(unittest.TestCase):
    """Real processes: a slowdown fails only when the second measurement shows it too."""

    def check(self, slow_runs):
        """Measures a reference against a build whose first `slow_runs` runs take twice as
        long, and returns the point and the problems. A measurement is 4 runs of each."""
        with tempfile.TemporaryDirectory() as tmp:
            engines = []
            for name, slow in (("reference", 0), ("head", slow_runs)):
                binary, log = os.path.join(tmp, name), os.path.join(tmp, name + ".log")
                with open(binary, "w") as f:
                    f.write(f"""#!/bin/sh
echo >> '{log}'
if [ $(wc -l < '{log}') -le {slow} ]; then sleep 0.4; else sleep 0.2; fi
echo '{{"outcome":{{"kind":"ok"}},"distinct":1,"generated":1,"depth":1}}'
""")
                os.chmod(binary, 0o700)
                engines.append(perf.parse_engine(f"{name}={binary}"))
            opts = args(["head"])
            opts.min_seconds, opts.confirm, opts.workers = 0.1, True, [1]
            opts.repeats, opts.warmup, opts.timeout = 3, True, 30
            opts.max_geomean_time = 9  # one model: its ratio is the geomean, not under test
            opts.answer_keys = perf.ANSWER_KEYS
            model = {"name": "m", "spec": "m.spock", "model": "m", "args": []}
            points = perf.measure(opts, engines, [model])
            return points[0], perf.compare(points, "reference", opts)

    def test_a_real_slowdown_fails_both_measurements(self):
        point, problems = self.check(slow_runs=1000)
        self.assertIn("confirm", point)
        self.assertEqual(len(problems), 1)
        self.assertIn(", then ", problems[0])

    def test_a_slowdown_that_does_not_repeat_passes(self):
        point, problems = self.check(slow_runs=4)
        self.assertIn("confirm", point)
        self.assertEqual(problems, [])

    def test_a_build_within_the_limits_is_measured_once(self):
        point, problems = self.check(slow_runs=0)
        self.assertNotIn("confirm", point)
        self.assertEqual(problems, [])

    def test_the_second_measurement_must_succeed_and_agree(self):
        for second in (dict(run(10.0, 100.0), failed=True), run(10.0, 100.0, "b")):
            point = {"model": "m", "workers": 1,
                     "engines": {"reference": run(10.0, 100.0), "head": run(20.0, 100.0)},
                     "confirm": {"engines": {"reference": run(10.0, 100.0), "head": second}}}
            opts = args(["head"])
            opts.max_geomean_time = 9
            problems = perf.compare([point], "reference", opts)
            self.assertEqual(len(problems), 1)
            self.assertIn("second measurement", problems[0])

    def test_each_limit_needs_its_own_second_measurement(self):
        point = {"model": "m", "workers": 1,
                 "engines": {"reference": run(10.0, 100.0), "head": run(20.0, 100.0)},
                 "confirm": {"engines": {"reference": run(10.0, 100.0),
                                         "head": run(10.0, 200.0)}}}
        opts = args(["head"])
        opts.max_geomean_time = 9
        self.assertEqual(perf.compare([point], "reference", opts), [])


def crossed(distinct):
    """A spock reference and a warpspec engine whose own answers differ in shape, agreeing or
    not on the common answer."""
    spock = {**run(1.0, 10.0, {"outcome": {"kind": "ok"}, "generated": 7}), "kind": "spock",
             "common": {"passed": True, "distinct": 5, "depth": 2}}
    warpspec = {**run(1.0, 10.0, {"passed": True, "distinct": distinct, "depth": 2}),
                "kind": "warpspec",
                "common": {"passed": True, "distinct": distinct, "depth": 2}}
    return {"model": "m", "workers": 1, "engines": {"spock": spock, "warpspec": warpspec}}


class Kinds(unittest.TestCase):
    def test_a_bare_binary_is_spock(self):
        self.assertEqual(perf.parse_engine("a=bin/spock,SPOCK_PACK=0")["kind"], "spock")

    def test_a_prefix_names_the_kind(self):
        engine = perf.parse_engine("w=warpspec:bin/warpspec,WARPSPEC_CACHE_DIR=c")
        self.assertEqual((engine["kind"], os.path.basename(engine["bin"]), engine["env"]),
                         ("warpspec", "warpspec", {"WARPSPEC_CACHE_DIR": "c"}))

    def test_kinds_agree_on_the_common_answer(self):
        self.assertEqual(perf.compare([crossed(5)], "spock", args([])), [])

    def test_kinds_disagree_on_the_common_answer(self):
        self.assertEqual(len(perf.compare([crossed(6)], "spock", args([]))), 1)

    def test_common_answers_read_each_report(self):
        self.assertEqual(
            perf.common({"outcome": {"kind": "ok"}, "distinct": 5, "depth": 2}, "spock"),
            perf.common({"result": "ok", "stats": {"distinct": 5, "depth": 2}}, "warpspec"))

    def test_warpspec_skips_its_cache_unless_given_one(self):
        model = {"tla": "S.tla", "cfg": "S.cfg"}
        cold = perf.parse_engine("w=warpspec:ws")
        warm = perf.parse_engine("w=warpspec:ws,WARPSPEC_CACHE_DIR=c")
        self.assertIn("--no-cache", perf.warpspec_command(cold, model, 4))
        self.assertNotIn("--no-cache", perf.warpspec_command(warm, model, 4))


class EngineRoot(unittest.TestCase):
    MODEL = {"name": "m", "spec": "/shared/specs/a.spock", "rel": "specs/a.spock",
             "model": "x", "args": []}

    def test_an_engine_without_a_root_reads_the_shared_spec(self):
        engine = {"name": "old", "bin": "/b", "env": {}}
        self.assertEqual(perf.spock_command(engine, self.MODEL, 1)[-1], "/shared/specs/a.spock")

    def test_an_engine_root_reroots_the_spec(self):
        engine = {"name": "head", "bin": "/b", "env": {}, "root": "/new"}
        self.assertEqual(perf.spock_command(engine, self.MODEL, 1)[-1], "/new/specs/a.spock")

    def test_exact_is_explicit_for_both_new_engines_and_opt_in_for_the_harness(self):
        for name in ("upstream", "head", "head-unpacked"):
            engine = perf.parse_engine(f"{name}=bin/spock")
            self.assertNotIn("--exact", perf.spock_command(engine, self.MODEL, 4))
            engine["exact"] = True
            cmd = perf.spock_command(engine, self.MODEL, 4)
            for flag in ("--exact", "--local", "--no-cache", "--no-config", "--ignore-expect"):
                self.assertEqual(cmd.count(flag), 1)
            self.assertEqual(cmd[cmd.index("--workers") + 1], "4")

    def test_only_pre_import_vrai_uses_implicit_exact_search(self):
        engine = dict(perf.parse_engine("before=bin/spock"), exact=True, vrai_015=True)
        cmd = perf.spock_command(engine, self.MODEL, 1)
        self.assertIn("--no-config", cmd)
        self.assertIn("--ignore-expect", cmd)
        self.assertFalse({"--exact", "--local", "--reduce", "--por", "--coi"}.intersection(cmd))

    def test_missing_counts_or_a_different_request_cannot_agree_by_accident(self):
        good = dict(spec=self.MODEL["spec"], model="x", outcome={"kind": "ok"},
                    distinct=4, generated=9, depth=3, trace=[], unchecked=[])
        self.assertTrue(perf.complete_exact(good, self.MODEL["spec"], "x"))
        for bad in (None, {}, dict(good, model="y"), dict(good, spec="other.spock"),
                    dict(good, generated=None), dict(good, depth=True), dict(good, distinct=0),
                    dict(good, unchecked=["inv"]), dict(good, trace=None),
                    dict(good, outcome={"kind": "error"})):
            self.assertFalse(perf.complete_exact(bad, self.MODEL["spec"], "x"), bad)


class ShardedLoad(unittest.TestCase):
    def test_merged_shards_enforce_global_geomean_and_reject_duplicates(self):
        import json
        import subprocess
        import tempfile

        engines = [{"name": "upstream"}, {"name": "head"}]
        s0 = {"engines": engines, "points": [
            {"model": "m0", "workers": 1, "engines": {"upstream": run(10.0, 100.0), "head": run(10.8, 100.0)}},
            {"model": "m2", "workers": 1, "engines": {"upstream": run(10.0, 100.0), "head": run(10.8, 100.0)}},
        ]}
        s1 = {"engines": engines, "points": [
            {"model": "m1", "workers": 1, "engines": {"upstream": run(10.0, 100.0), "head": run(10.8, 100.0)}},
            {"model": "m3", "workers": 1, "engines": {"upstream": run(10.0, 100.0), "head": run(10.8, 100.0)}},
        ]}
        with tempfile.TemporaryDirectory() as tmp:
            p0 = os.path.join(tmp, "s0.json")
            p1 = os.path.join(tmp, "s1.json")
            out = os.path.join(tmp, "merged.json")
            with open(p0, "w") as f:
                json.dump(s0, f)
            with open(p1, "w") as f:
                json.dump(s1, f)
            base_cmd = [
                sys.executable, "-B", os.path.join(os.path.dirname(__file__), "perf.py"),
                "--engine", "upstream=/bin/true", "--engine", "head=/bin/true",
                "--models", os.path.join(os.path.dirname(__file__), "models.txt"),
            ]
            # Global geomean (+8.0% > +5.0%) fails across merged shards and writes merged output.
            res = subprocess.run(
                base_cmd + ["--load", p0, "--load", p1, "--out", out, "--check", "--gate", "head"],
                capture_output=True, text=True,
            )
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("geomean +8.0%", res.stdout)
            with open(out) as f:
                self.assertEqual(len(json.load(f)["points"]), 4)
            # Duplicate model across shards is rejected.
            dup = subprocess.run(
                base_cmd + ["--load", p0, "--load", p0, "--check", "--gate", "head"],
                capture_output=True, text=True,
            )
            self.assertNotEqual(dup.returncode, 0)
            self.assertIn("duplicate point", dup.stderr)

    def test_perf_check_workflow_step_layout(self):
        """Exercise spock-perf.yml's perf-check step from spock/bench/perf against <ws>/shards."""
        import json
        import re
        import shutil
        import subprocess
        import tempfile

        here = os.path.dirname(os.path.abspath(__file__))
        repo_root = os.path.abspath(os.path.join(here, "..", "..", ".."))
        with open(os.path.join(repo_root, ".github", "workflows", "spock-perf.yml")) as f:
            wf = f.read()
        m = re.search(
            r"name: Verify shard provenance and enforce 14-model regression gate\n"
            r"        working-directory: spock/bench/perf\n"
            r"        run: \|\n((?:          .*\n)+)",
            wf,
        )
        self.assertIsNotNone(m, "perf-check step not found in spock-perf.yml")
        script = "\n".join(line[10:] for line in m.group(1).splitlines())

        with open(os.path.join(here, "models.txt")) as f:
            models = [
                line.split()[0]
                for line in f
                if line.strip() and not line.lstrip().startswith("#")
            ]
        self.assertEqual(len(models), 14)

        with tempfile.TemporaryDirectory() as tmp:
            perf_dir = os.path.join(tmp, "spock", "bench", "perf")
            os.makedirs(perf_dir)
            for fname in ("perf.py", "models.txt", "justfile"):
                shutil.copy(os.path.join(here, fname), os.path.join(perf_dir, fname))
            engines = [{"name": "upstream"}, {"name": "head"}, {"name": "head-unpacked"}]
            for shard in (0, 1):
                sdir = os.path.join(tmp, "shards", f"spock-perf-shard-{shard}")
                os.makedirs(sdir)
                with open(os.path.join(sdir, "provenance.txt"), "w") as f:
                    f.write("provenance-match\n")
                pts = []
                for i, model in enumerate(models):
                    if i % 2 == shard:
                        for w in (1, 4):
                            pts.append({
                                "model": model, "workers": w,
                                "engines": {
                                    "upstream": run(1.0, 50.0),
                                    "head": run(1.0, 50.0),
                                    "head-unpacked": run(1.0, 50.0),
                                },
                            })
                with open(os.path.join(sdir, f"perf-shard-{shard}.json"), "w") as f:
                    json.dump({"engines": engines, "points": pts}, f)

            env = {k: v for k, v in os.environ.items() if k != "GITHUB_EVENT_NAME"}
            res = subprocess.run(
                ["bash", "-euo", "pipefail", "-c", script],
                cwd=perf_dir, env=env, capture_output=True, text=True,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertTrue(os.path.isfile(os.path.join(tmp, "spock", "provenance.txt")))
            self.assertTrue(os.path.isfile(os.path.join(tmp, "spock", "perf.json")))
            self.assertTrue(os.path.isfile(os.path.join(tmp, "spock", "perf.md")))
            with open(os.path.join(tmp, "spock", "perf.json")) as f:
                self.assertEqual(len(json.load(f)["points"]), 28)


if __name__ == "__main__":
    unittest.main()
