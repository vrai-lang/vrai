"""Run from the repository root with the verdicts workflow's binaries.

Every kind of range type bound, in every place a type can hold it, read by spock check and by the
translator. CI runs it on GitHub's runners. Both must give the verdict that RFD0001 gives: `lo..hi` with `hi <= lo` is empty, and a
bound that overflows is an error: spock reports it, and the translator rejects the model.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import tempfile
import unittest

import elabdiff as diff

PIPELINE = Path(os.getenv("PIPELINE", "formal/Pipeline/.lake/build/bin/pipeline")).resolve()
BIN = Path(os.getenv("SPOCK_BIN_DIR", "spock/target/release")).resolve()
MIN, MAX = -(2**63), 2**63 - 1
# F and T are known only by running a function, K only from the model.
PRELUDE = """const MN: Int = -9223372036854775807 - 1;
const MX: Int = 9223372036854775807;
const F: Int = least();
const T: Int = three();
const K: Int;

fn least() -> Int {
    -9223372036854775807 - 1
}

fn three() -> Int {
    3
}
"""
MODEL = """model m {
    const K = -9223372036854775807 - 1;
    init = State::init;
    next = State::next;
    invariants = [State::safe];
    deadlock = false;
}
"""
# Each range as written, with the least and greatest Int it holds (empty when they cross).
# Keep them short: the translator builds a range as a list, so a long one exhausts memory.
RANGES = {
    "small": ("0..3", 0, 2),
    "inclusive_max": ("MX..=MX", MAX, MAX),
    "top_two": ("(MX - 1)..=MX", MAX - 1, MAX),
    "exclusive_max": ("(MX - 1)..MX", MAX - 1, MAX - 1),
    "only_min": ("MN..=MN", MIN, MIN),
    "one_from_min": ("MN..(MN + 1)", MIN, MIN),
    "empty_at_max": ("MX..MX", MAX, MAX - 1),
    "inclusive_end_min": ("0..=MN", 0, MIN),
    "end_min_sum": ("0..(-9223372036854775807 - 1)", 0, MIN - 1),
    "end_min_literal": ("0..-9223372036854775808", 0, MIN - 1),
    "end_min_negated": ("0..(-MX - 1)", 0, MIN - 1),
    "end_min_const": ("0..MN", 0, MIN - 1),
    "end_min_function": ("0..F", 0, MIN - 1),
    "end_min_given": ("0..K", 0, MIN - 1),
    "both_min": ("MN..MN", MIN, MIN - 1),
    "both_min_function": ("F..F", MIN, MIN - 1),
    "end_function": ("0..T", 0, 2),
    "start_function_end_min": ("T..MN", 3, MIN - 1),
}
assert all(high - low < 8 for _, low, high in RANGES.values())
# Bounds with no value.
ERRORS = {
    "start_overflows_end_min": "(MX + 1)..MN",
    "start_overflows": "(MX + 1)..3",
    "end_overflows": "0..(MX + 1)",
    "inclusive_end_overflows": "0..=(MN - 1)",
}
# A value holding no member of the range, for the types that have one. Over an empty range it is all
# there is, and it must be safe.
VACANT = {
    "set": "{}", "seq": "[]", "map_key": "{}", "map_value": "{}", "option": "None",
    "set_of_sets": "{}", "map_of_sets": "{}", "seq_of_options": "[]", "set_of_structs": "{}",
    "variant": "V::B", "set_of_variants": "{}", "alias": "{}",
}
# A type holding the range, and a value of it holding {v}.
SHAPES = {
    "field": ("", "{R}", "{v}"),
    "set": ("", "Set<{R}>", "{{{v}}}"),
    "seq": ("", "Seq<{R}>", "[{v}]"),
    "map_key": ("", "Map<{R}, Bool>", "{{{v} -> true}}"),
    "map_value": ("", "Map<Bool, {R}>", "{{true -> {v}}}"),
    "option": ("", "Option<{R}>", "Some({v})"),
    "tuple": ("", "({R}, Bool)", "({v}, true)"),
    "set_of_sets": ("", "Set<Set<{R}>>", "{{{{{v}}}}}"),
    "map_of_sets": ("", "Map<Bool, Set<{R}>>", "{{true -> {{{v}}}}}"),
    "seq_of_options": ("", "Seq<Option<{R}>>", "[Some({v})]"),
    "struct": ("struct Inner {{ y: {R} }}", "Inner", "Inner {{ y: {v} }}"),
    "set_of_structs": ("struct Inner {{ y: {R} }}", "Set<Inner>", "{{Inner {{ y: {v} }}}}"),
    "variant": ("type V = | A {{ y: {R} }} | B", "V", "V::A {{ y: {v} }}"),
    "set_of_variants": ("type V = | A {{ y: {R} }} | B", "Set<V>", "{{V::A {{ y: {v} }}}}"),
    "alias": ("type N = {R};", "Set<N>", "{{{v}}}"),
}


def spell(n: int) -> str:
    names = {MIN: "MN", MIN + 1: "(MN + 1)", MAX: "MX", MAX - 1: "(MX - 1)"}
    return names.get(n, str(n))


def program(decls: str, fields: str, values: str, safe: str = "true") -> str:
    return f"""{PRELUDE}
{decls}
struct State {{
    {fields},
}}

impl State {{
    action init() -> State {{
        State {{ {values} }}
    }}

    action next(self) -> State {{
        self
    }}

    fn safe(self) -> Bool {{
        {safe}
    }}
}}

{MODEL}"""


def cases() -> dict[str, tuple[str, str]]:
    """Name to the program and the verdict it must get."""
    out = {}
    for shape, (decls, ty, value) in SHAPES.items():
        def build(R, v):
            return program(decls.format(R=R), "x: " + ty.format(R=R), "x: " + value.format(v=v))

        for name, (R, lo, hi) in RANGES.items():
            outside = 0 if lo > hi else lo - 1 if lo > MIN else hi + 1
            if lo <= hi:
                out[f"{shape}__{name}__member"] = (build(R, spell(lo)), "safe")
            elif shape in VACANT:
                source = program(decls.format(R=R), "x: " + ty.format(R=R), "x: " + VACANT[shape])
                out[f"{shape}__{name}__vacant"] = (source, "safe")
            out[f"{shape}__{name}__stranger"] = (build(R, spell(outside)), "unsafe")
        for name, R in ERRORS.items():
            out[f"{shape}__{name}"] = (build(R, "0"), "overflow")

    def holds(condition: bool) -> str:
        return "safe" if condition else "unsafe"

    # The same bounds as a binder's domain and as a set expression.
    for name, (R, lo, hi) in RANGES.items():
        for kind, decls, safe, expected in [
            ("all_of_type", f"type N = {R};", "all n: N { false }", holds(lo > hi)),
            ("some_of_type", f"type N = {R};", "exists n: N { true }", holds(lo <= hi)),
            ("all_in_range", "", f"all n in ({R}) {{ false }}", holds(lo > hi)),
            ("member_of_range", "", f"!(0 in ({R}))", holds(not lo <= 0 <= hi)),
        ]:
            out[f"{kind}__{name}"] = (program(decls, "x: Int", "x: 0", safe), expected)
    # One constant is an exclusive end and an inclusive one: the inclusive one still has no value,
    # with a value to check against it or with none.
    for name, y in [("shared_end", "{0}"), ("shared_end_vacant", "{}")]:
        out[name] = (program("", "x: Set<0..MN>,\n    y: Set<0..=(MN - 1)>", f"x: {{}}, y: {y}"),
                     "overflow")
    return out


def spock_verdict(report: dict) -> str:
    """safe, unsafe (a violation), overflow, or anything else spock said, which no case wants."""
    outcome = report.get("outcome")
    if outcome is None:
        return str(report)[:200]
    if outcome["kind"] != "error":
        return diff.spock_class(report)
    message = outcome.get("message", "")
    return "overflow" if "overflow" in message else f"error: {message[:200]}"


class Bounds(unittest.TestCase):
    def test_spock_and_the_translator_read_every_bound_alike(self):
        wanted = cases()
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            for name, (source, _) in wanted.items():
                (work / f"{name}.spock").write_text(source)
            diff.dump_graphs(BIN / "examples/ast_dump", work / "graphs",
                             [f"{name}.spock" for name in wanted], work)

            def verdicts(name):
                rust = diff.last_json(diff.run(
                    [BIN / "spock", "check", "--json", "--no-cache", "--ignore-expect",
                     "--model", "m", work / f"{name}.spock"], timeout=120))
                graph = work / "graphs" / f"{name}.json"
                lean = diff.last_json(diff.run([PIPELINE, "verdict", graph, "m"], timeout=120))
                # A rejection names the model; last_json's answer to a crash does not.
                said = "rejected" if "model" in lean and "rejected" in lean else lean.get("verdict")
                return spock_verdict(rust), said or str(lean)[:200]

            with ThreadPoolExecutor(4) as pool:
                got = dict(zip(wanted, pool.map(verdicts, wanted)))
        wrong = [f"{name}: want {expected}, spock {got[name][0]}, translator {got[name][1]}"
                 for name, (_, expected) in wanted.items()
                 # The translator rejects a model with a bound that has no value.
                 if got[name] != (expected, "rejected" if expected == "overflow" else expected)]
        if wrong:
            self.fail(f"{len(wrong)} of {len(wanted)} cases\n" + "\n".join(wrong))


if __name__ == "__main__":
    unittest.main()
