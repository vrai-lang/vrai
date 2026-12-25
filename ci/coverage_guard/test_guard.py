"""The comparison of guard.py on made-up observations. Needs no binary and no Lean."""
from collections.abc import Callable
import copy
from pathlib import Path
import tempfile
import unittest

import guard
import observe

Seen = tuple[dict, dict[str, str]]
FINITE, SYMBOLIC = guard.FIXTURES["finite"], guard.FIXTURES["symbolic"]


def observer(change: Callable[[str, dict], None] = lambda label, seen: None) -> Callable[..., Seen]:
    """A checker that treats every model alike, but for what `change` does and for the planted budget."""

    def observe_(label: str, variant: guard.Variant, seed: dict[str, str] | None = None) -> Seen:
        identity = dict(name=variant.model, path=variant.path, text=variant.text)
        planted = seed is not None and all(identity[k] == v for k, v in seed.items())
        seen = dict(settings=dict(consent=False, limit=2000, hint=None),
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

        for change in (route, option, certificate, obligation, budget, verdict):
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

        for change, why in ((unverified, "expected a full proof"), (empty, "nothing to compare")):
            with self.subTest(why), self.assertRaisesRegex(guard.Failure, why):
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
            bench = guard.Bench(Path("spock"), Path(place))
            for name, fixture in guard.FIXTURES.items():
                base, *others = guard.variants(fixture)
                at = bench.source(base)
                self.assertEqual([v.name for v in others if bench.source(v) != at], ["moved"], name)

    def test_a_read_of_a_table_or_a_hint_is_found_and_lean_is_not(self) -> None:
        front = guard.ROOT / guard.FRONTEND
        lines = [f'12 openat(AT_FDCWD, "{front}/cli/../v11_sym/SymHint.lean", O_RDONLY|O_CLOEXEC) = 3',
                 f'12 openat(AT_FDCWD, "{front}/cli/check.py", O_RDONLY) = 3',
                 f'13 openat(AT_FDCWD, "{front}/cli/absent.tsv", O_RDONLY) = -1 ENOENT (No such file or directory)',
                 '13 openat(AT_FDCWD, "/etc/passwd", O_RDONLY) = 4']
        self.assertEqual(guard.forbidden(lines), [])
        lines += [f'14 openat(AT_FDCWD, "{front}/cli/../v11_sym/targets.tsv", O_RDONLY <unfinished ...>',
                  f'14 open("{front}/v11_sym/hints/barriers.spock", O_RDONLY) = 5']
        self.assertEqual(guard.forbidden(lines),
                         [f"{guard.FRONTEND}/v11_sym/hints/barriers.spock", f"{guard.FRONTEND}/v11_sym/targets.tsv"])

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
