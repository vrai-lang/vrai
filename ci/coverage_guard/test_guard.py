"""The comparison of guard.py on made-up observations. Needs no binary and no Lean."""
from collections.abc import Callable
import copy
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

import guard
import observe

Seen = tuple[dict, dict[str, str]]
FINITE, SYMBOLIC = guard.FIXTURES["finite"], guard.FIXTURES["symbolic"]


def observer(change: Callable[[str, dict], None] = lambda label, seen: None) -> Callable[..., Seen]:
    """A checker that treats every model alike, but for what `change` does and for the planted budget."""

    def observe_(label: str, variant: guard.Variant, seed: dict[str, str] | None = None) -> Seen:
        identity = dict(name=variant.model, path=variant.path, text=variant.text)
        planted = seed is not None and all(identity[k] == v for k, v in seed.items())
        seen = dict(settings=dict(consent=False, limit=2000, hint=None), engine=["constrained", "states"], attempt=1800,
                    processes=[dict(command=["lean", "Verify.lean"], limits=dict(seconds=121 if planted else 120))],
                    jobs=[dict(route="whole", certificates={},
                               obligations={"Verify.lean": f"theorem verified : Claim {variant.model}"})])
        result = dict(status="verified-full", engine="finite", receipt=dict(request=label, statement="Claim"))
        exit_code = 0
        change(label, dict(seen=seen, result=result))
        return guard.shape(seen, exit_code, result, variant.renames), identity

    return observe_


class Guard(unittest.TestCase):
    def test_a_checker_that_treats_all_alike_passes_and_every_planted_budget_is_found(self) -> None:
        observe_ = observer()
        guard.planted("finite", FINITE, observe_, guard.compare("finite", FINITE, observe_))

    def test_each_compared_part_trips_alone(self) -> None:
        def route(at: dict) -> None:
            at["seen"]["jobs"][0]["route"] = "other"

        def option(at: dict) -> None:
            at["seen"]["processes"][0]["command"].append("cap=8")

        def certificate(at: dict) -> None:
            at["seen"]["jobs"][0]["certificates"]["sym.json"] = "{}"

        def obligation(at: dict) -> None:
            at["seen"]["jobs"][0]["obligations"]["Verify.lean"] += " weaker"

        def budget(at: dict) -> None:
            at["seen"]["processes"][0]["limits"]["seconds"] = 999

        def verdict(at: dict) -> None:
            at["result"]["statement"] = "less"

        def attempt(at: dict) -> None:
            at["seen"]["attempt"] = 3600

        def engine(at: dict) -> None:
            at["seen"]["engine"] = None

        for change in (route, option, certificate, obligation, budget, verdict, attempt, engine):
            for variant in guard.CHANGES:
                def keyed(label: str, at: dict) -> None:
                    if label == f"finite-{variant}":
                        change(at)

                with self.subTest(change=change.__name__, variant=variant):
                    with self.assertRaisesRegex(guard.Failure, f"finite-{variant}: .*depends on which model"):
                        guard.compare("finite", FINITE, observer(keyed))

    def test_help_that_comes_with_the_request_is_refused_even_if_every_variant_gets_it(self) -> None:
        for name, value in dict(symbolic=dict(source="0"), hint={}, consent=True).items():
            def helped(label: str, at: dict) -> None:
                at["seen"]["settings"][name] = value

            with self.subTest(setting=name), self.assertRaisesRegex(guard.Failure, "more than the source"):
                guard.compare("finite", FINITE, observer(helped))

    def test_a_base_without_a_full_proof_or_without_obligations_is_no_evidence(self) -> None:
        def unverified(label: str, at: dict) -> None:
            at["result"]["status"] = "unverified"

        def empty(label: str, at: dict) -> None:
            at["seen"]["jobs"].clear()

        def unlimited(label: str, at: dict) -> None:
            at["seen"]["processes"].clear()

        for change, why in ((unverified, "expected a full proof"), (empty, "nothing to compare"), (unlimited, "nothing to compare")):
            with self.subTest(change=change.__name__), self.assertRaisesRegex(guard.Failure, why):
                guard.compare("finite", FINITE, observer(change))

    def test_an_override_that_does_nothing_is_reported_as_missed(self) -> None:
        plain = observer()

        def deaf(label: str, variant: guard.Variant, seed: dict[str, str] | None = None) -> Seen:
            return plain(label, variant)

        with self.assertRaisesRegex(guard.Failure, "missed a budget"):
            guard.planted("finite", FINITE, deaf, guard.compare("finite", FINITE, deaf))

    def test_each_variant_changes_only_what_it_says(self) -> None:
        for name, fixture in guard.FIXTURES.items():
            base, moved, renamed, laid = guard.variants(fixture)
            with self.subTest(name):
                self.assertEqual((moved.text, moved.model), (base.text, base.model))
                self.assertNotEqual(moved.path, base.path)
                for old in fixture.renames.keys() - {"init", "next"}:
                    code = "\n".join(x for x in renamed.text.splitlines() if not x.startswith("//"))
                    self.assertNotRegex(code, rf"\b{old}\b")
                self.assertEqual(guard.restored(renamed.text, renamed.renames), base.text)
                bare = ["".join(x for x in t.splitlines() if not x.lstrip().startswith("//")).split()
                        for t in (base.text, laid.text)]
                self.assertEqual("".join(bare[0]), "".join(bare[1]))
                self.assertNotEqual(laid.text, base.text)

    def test_only_the_moved_variant_is_at_another_path(self) -> None:
        with tempfile.TemporaryDirectory() as place:
            bench = guard.Bench(Path("spock"), Path(place), guard.READS)
            for name, fixture in guard.FIXTURES.items():
                base, *others = guard.variants(fixture)
                at = bench.source(base)
                self.assertEqual([v.name for v in others if bench.source(v) != at], ["moved"], name)

    def test_only_the_library_and_the_checker_may_be_read(self) -> None:
        front, allowed = guard.ROOT / guard.FRONTEND, guard.READS | guard.library()
        lines = [f'12 openat(AT_FDCWD</tmp>, "{front}/cli/../v11_sym/SymHint.lean", O_RDONLY|O_CLOEXEC) = 3<{front}/v11_sym/SymHint.lean>',
                 f'12 openat(AT_FDCWD</tmp>, "{front}/cli/check.py", O_RDONLY) = 3<{front}/cli/check.py>',
                 f'13 openat(AT_FDCWD</tmp>, "{front}/cli/absent.tsv", O_RDONLY) = -1 ENOENT (No such file or directory)',
                 '13 openat(AT_FDCWD</tmp>, "/etc/passwd", O_RDONLY) = 4</etc/passwd>']
        self.assertEqual(guard.forbidden(lines, allowed), [])
        for line, name in (
                (f'14 openat(AT_FDCWD</tmp>, "{front}/cli/../v11_sym/targets.tsv", O_RDONLY <unfinished ...>', "v11_sym/targets.tsv"),
                (f'14 open("{front}/v11_sym/hints/barriers.spock", O_RDONLY) = 5', "v11_sym/hints/barriers.spock"),
                # Relative to where the process is, to a directory that it has open, and in two parts.
                (f'14 openat(AT_FDCWD<{front}/v11_cert>, "models.tsv", O_RDONLY) = 5<{front}/v11_cert/models.tsv>', "v11_cert/models.tsv"),
                (f'14 openat(7<{front}>, "v11_cert/models.tsv", O_RDONLY) = 5<{front}/v11_cert/models.tsv>', "v11_cert/models.tsv"),
                (f'14 <... openat resumed>) = 5<{front}/v11_cert/models.tsv>', "v11_cert/models.tsv"),
                (f'14 openat2(AT_FDCWD</tmp>, "{front}/v11_cert/models.tsv", {{flags=O_RDONLY}}, 24 <unfinished ...>', "v11_cert/models.tsv"),
                # Lean that is about some models and in no library.
                (f'14 openat(AT_FDCWD</tmp>, "{front}/v11_progress/CoffeeCan.lean", O_RDONLY) = 5', "v11_progress/CoffeeCan.lean")):
            with self.subTest(line=line):
                self.assertEqual(guard.forbidden([*lines, line], allowed), [f"{guard.FRONTEND}/{name}"])

    def test_only_dispatched_manifests_and_wrappers_are_scanned_and_allowed(self) -> None:
        checker = observe.load(guard.ROOT / guard.CHECKER)
        directory = f"{guard.FRONTEND}/statement_v11/"
        pins = {directory + name for name in (*checker.MANIFESTS.values(), checker.OMISSION[1],
                                              checker.INDUCTIVE[1], checker.HIDDEN[1], checker.CONTINUATION[1])}
        code = guard.route(guard.READS | guard.library())
        self.assertEqual({path for path in code if path.startswith(directory) and path.endswith(".json")}, pins)
        trace = [f'1 open("{guard.ROOT / path}", O_RDONLY) = 3' for path in pins]
        self.assertEqual(guard.opened(trace), pins)
        self.assertEqual(guard.forbidden(trace, guard.READS), [])
        for path in (directory + "p1_language.json", f"{guard.FRONTEND}/review_v11/contract.json"):
            line = f'1 open("{guard.ROOT / path}", O_RDONLY) = 3'
            self.assertEqual(guard.forbidden([line], guard.READS), [path])

    def test_declared_spec_route_is_scanned_and_only_runtime_inputs_are_read(self) -> None:
        scripts = {f"{guard.FRONTEND}/v11_ranked_map/{name}.py" for name in ("spec_run", "ranked", "declared")}
        rust = "spock/crates/spock/src/source_certificate/spec_rank.rs"
        code = guard.route(guard.READS | guard.library())
        self.assertEqual((scripts | {rust}) - code.keys(), set())
        self.assertIn("fn expected(", code[rust])
        self.assertNotIn("mod tests", code[rust])
        trace = [f'1 open("{guard.ROOT / path}", O_RDONLY) = 3' for path in scripts]
        self.assertEqual(guard.forbidden(trace, guard.READS), [])
        self.assertEqual(guard.known(code, guard.specs()), [])
        self.assertTrue(guard.known({rust: 'include_str!("table")'}, {"a.spock": b""}))

    def test_recurrence_route_scans_the_renderer_and_rust_receipt_validation(self) -> None:
        script = f"{guard.FRONTEND}/v11_recurrence/run.py"
        code = guard.route(guard.READS | guard.library())
        self.assertIn("def modules(", code[script])
        self.assertIn("receipt.conditional_recurrence", code[guard.REQUESTS])
        self.assertNotIn("mod tests", code[guard.REQUESTS])
        trace = [f'1 open("{guard.ROOT / path}", O_RDONLY) = 3' for path in (script, guard.REQUESTS)]
        self.assertEqual(guard.forbidden(trace, guard.READS), [guard.REQUESTS])

    def test_a_table_is_found_under_any_name(self) -> None:
        with tempfile.TemporaryDirectory() as place:
            root = Path(place).resolve()
            for name in ("cli/policy.json", "cli/Table.lean", "v11_sym/budgets", "cli/__pycache__/check.pyc", "spock/target/debug/table"):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("")
                with self.subTest(name):
                    self.assertEqual(guard.forbidden([f'1 openat(AT_FDCWD</>, "{root / name}", O_RDONLY) = 3'], guard.READS, root),
                                     [name])

    def test_a_table_inside_the_code_is_found_by_the_file_or_its_digest(self) -> None:
        specs = {"spock/specs/barriers.spock": b"model six {}"}
        plain = "# The `.spock` syntax, probe.spock, my_barriers.spock\nLIMITS = {}\n"
        self.assertEqual(guard.known({guard.CHECKER: plain, guard.REQUESTS: plain}, specs), [])
        digest = guard.sha256(specs["spock/specs/barriers.spock"]).hexdigest()
        rows = dict(path='LIMITS = {("spock/specs/barriers.spock", "six"): 200}', name='LIMITS = {"barriers.spock::six": 200}',
                    digest=f'LIMITS = {{"{digest}": 200}}', upper=f'LIMITS = {{"{digest.upper()}": 200}}')
        for key, row in rows.items():
            with self.subTest(key):
                self.assertEqual(len(guard.known({guard.CHECKER: plain + row}, specs)), 1)
        self.assertEqual(len(guard.known({guard.REQUESTS: 'const T: &str = include_str!("limits.txt");'}, specs)), 1)

    def test_a_table_inside_the_code_is_found_by_the_names_of_two_models(self) -> None:
        specs = {"spock/specs/a.spock": b"model six {}\n  model two_procs {}\nmodel trace {}\nmodel fair {}\n",
                 "ci/b.spock": b"model limit {}\nmodel seconds {}\n"}
        for quiet in ('x = {"six": 1}', "# six and two_procs", 'say("the six and the two_procs")', '["trace", "fair", "six"]',
                      '["limit", "seconds"]'):
            with self.subTest(quiet=quiet):
                self.assertEqual(guard.known({guard.CHECKER: quiet}, specs), [])
        for table in ('{"six": 1, "two_procs": 2}', "['six', 'two_procs']", "six\t1\ntwo_procs\t2", '{"a::six": 1, "a::two_procs": 2}',
                      '| "six" => 1\n  | "two_procs" => 2'):
            with self.subTest(table=table):
                self.assertRegex(guard.known({guard.CHECKER: table}, specs)[0], "the models six, two_procs")

    def test_a_table_in_the_proposer_or_statement_pins_is_found(self) -> None:
        auto = f"{guard.FRONTEND}/v11_sym/auto"
        code = guard.route(guard.READS | guard.library())
        for name in (f"{auto}/propose.py", f"{auto}/policy.py", f"{auto}/Request.lean",
                     f"{guard.FRONTEND}/cli/induction.py", f"{guard.FRONTEND}/statement_v11/p1_omission.json",
                     f"{guard.FRONTEND}/v11_recurrence/run.py"):
            with self.subTest(name):
                self.assertEqual(guard.known({name: code[name]}, guard.specs()), [])
                planted = code[name] + '\nBUDGETS = {"six": 1, "two_procs": 2}\n'
                self.assertIn("the models six, two_procs", guard.known(code | {name: planted}, guard.specs())[0])
        for table in (f"{guard.FRONTEND}/canonical/jobs.py", f"{guard.FRONTEND}/census/files.tsv", f"{auto}/hints.json"):
            with self.subTest(table):
                self.assertNotIn(table, guard.READS | guard.library())

    def test_without_any_spec_to_look_for_the_code_is_not_cleared(self) -> None:
        with self.assertRaisesRegex(guard.Failure, "no .spock file"):
            guard.known({guard.CHECKER: ""}, {})

    def test_a_run_whose_trace_does_not_show_the_checker_fails(self) -> None:
        """The run itself is fine each time, and so is every file in the trace."""
        checker = f'1 openat(AT_FDCWD</tmp>, "{guard.ROOT / guard.CHECKER}", O_RDONLY) = 3<{guard.ROOT / guard.CHECKER}>\n'
        elsewhere = '1 openat(AT_FDCWD</tmp>, "/etc/hosts", O_RDONLY) = 3</etc/hosts>\n'
        base = guard.variants(FINITE)[0]
        record = dict(identity={}, settings={}, engine=None, attempt=1800, processes=[], jobs=[])
        for name, trace, passes in (("missing", None, False), ("empty", "", False), ("elsewhere", elsewhere, False),
                                    ("whole", elsewhere + checker, True)):
            with self.subTest(name), tempfile.TemporaryDirectory() as at, mock.patch.object(sys, "platform", "linux"):
                place = Path(at).resolve()
                bench = guard.Bench(place / "spock", place, guard.READS)
                bench.prepare()
                (place / "said").write_text(json.dumps(dict(result=dict(status="verified-full"))))
                (place / "record").write_text(json.dumps(record))
                (place / "opened").write_text(trace or "")
                write = "" if trace is None else f'cat "{place}/opened" > "$2"; '
                for path, script in ((place / "spock", f'cat "{place}/record" > "$COVERAGE_GUARD_RECORD"; cat "{place}/said"'),
                                     (place / "bin/strace", f'while [ "$1" != -o ]; do shift; done; {write}shift 2; exec "$@"')):
                    path.write_text(f"#!/bin/sh\n{script}\n")
                    path.chmod(0o755)
                if passes:
                    bench.observe("finite-base", base)
                else:
                    with self.assertRaisesRegex(guard.Failure, "strace"):
                        bench.observe("finite-base", base)

    def test_lookups_that_the_trace_does_not_show_are_reported_as_missed(self) -> None:
        class Bench:
            def __init__(self, files: list[str]) -> None:
                self.files = files

            def observe(self, label: str, variant: guard.Variant, tables: list[str]) -> Seen:
                if self.files:
                    raise guard.Extra(label, self.files)
                return {}, {}

        guard.consulted("finite", FINITE, Bench(guard.LANE_TABLES))
        with self.assertRaisesRegex(guard.Failure, "missed a lookup"):
            guard.consulted("finite", FINITE, Bench([]))
        with self.assertRaises(guard.Extra):
            guard.consulted("finite", FINITE, Bench(guard.LANE_TABLES[:1]))

    def test_the_record_has_the_limit_of_an_attempt_and_what_the_engine_said_but_no_states(self) -> None:
        request = dict(model="m", graph=dict(files=[dict(path="a.spock", ast={})]), limit=2000, engine=dict(states=[1], constrained=False))
        record = observe.recorded(SimpleNamespace(ATTEMPT_SECONDS=1800), request, [], [])
        self.assertEqual((record["attempt"], record["engine"], record["settings"]), (1800, ["constrained", "states"], dict(limit=2000)))
        self.assertIsNone(observe.recorded(SimpleNamespace(ATTEMPT_SECONDS=1), dict(request, engine=None), [], [])["engine"])

    def test_the_planted_budget_is_keyed_and_touches_one_limit(self) -> None:
        class Checker:
            JOB_SECONDS = 120

        request = dict(model="m", graph=dict(files=[dict(path="a.spock", ast=dict(items=[]))]))
        known = observe.identity(request)
        for key in guard.CHANGES.values():
            hit, miss = Checker(), Checker()
            observe.plant(hit, request, {key: known[key]})
            observe.plant(miss, copy.deepcopy(request), {key: "another"})
            self.assertEqual((hit.JOB_SECONDS, miss.JOB_SECONDS), (121, 120), key)


if __name__ == "__main__":
    unittest.main()
