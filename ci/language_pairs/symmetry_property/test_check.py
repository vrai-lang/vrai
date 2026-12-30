"""Apply the same mutations to offline samples and to the eight installed calls."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from copy import deepcopy
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import unittest

from ci.language_pairs.symmetry_property import check
from ci.language_pairs.symmetry_property.check import ACCUMULATE, ENTRY, SINGLE


def samples() -> tuple[dict, dict]:
    # Only the external parser and CLI replies are synthetic. --live replaces both.
    graph = dict(entry=ENTRY, files=[dict(path=ENTRY, ast={})], models=[SINGLE, ACCUMULATE], lowered={})
    states = [dict(seen=[]), dict(seen=["a"]), dict(seen=["a", "b"])]
    cases = {}
    for side, source in check.sources().items():
        cases[side] = {}
        for model in (SINGLE, ACCUMULATE):
            broken = model == ACCUMULATE
            command = [check.BIN, "check", ENTRY, "--model", model]
            stock = dict(version=1, spec=ENTRY, model=model, expected="ok", passed=False,
                         expectation_matched=False, seconds=0.01, warnings=[], trace=[], unchecked=[])
            attempts = []
            if side == "original":
                code, exit_code = 150, 15
                stock.update(distinct=0, generated=0, depth=0, unchecked=["State::safe"],
                             outcome=dict(kind="error", cause="internal", message=check.REFUSAL, location=None))
                result = dict(status="unverified", reason="engine refused: " + check.REFUSAL, scope=None)
            else:
                code = exit_code = int(broken)
                stock.update(distinct=4 if broken else 3, generated=9 if broken else 7, depth=3 if broken else 2,
                             seen_set="plain", distinct_by_depth=[1, 3, 4] if broken else [1, 3],
                             outcome=dict(kind="ok"), passed=not broken, expectation_matched=not broken)
                request = min(check.request_digests(graph, model, states if broken else []))
                statement = "TemporalStatementV11.Claim"
                status = "refuted" if broken else "verified-full"
                result = dict(status=status, engine="finite", semantics="v1.1",
                              receipt=dict(statement=statement, request=request),
                              temporal=dict(request=request, properties=[
                                  dict(position=3, index=0, standing="selected", open=False)]))
                if broken:
                    stock.update(outcome=dict(kind="property", name="State::safe"), back_to=2,
                                 trace=[dict(action=None if i == 0 else "State::accumulate", args=[], state=s)
                                        for i, s in enumerate(states)])
                    result.update(failure=dict(propertyFalse=dict(position=3, index=0)), states=3,
                                  scope=dict(omitted=[], constraints=[], pending=[]))
                    result["temporal"]["lasso"] = dict(states=deepcopy(states), back=None)
                attempts.append(dict(model=model, request=request, status=status, statement=statement,
                                     route="lasso" if broken else "whole", reason="-",
                                     replay=dict(processes=1), audit=dict(processes=1)))
            answer = dict(model=model, experimental=True, unsigned=True, profile=check.CORPUS["PROFILE"],
                          result=result)
            digest = sha256(source).hexdigest()
            cases[side][model] = dict(
                ordinary=dict(command=command + check.ORDINARY, source=digest, exit=code, report=stock, attempts=[]),
                experimental=dict(command=command + check.FLAGS, source=digest, exit=exit_code, report=answer,
                                  attempts=attempts))
    return graph, cases


class Guards(unittest.TestCase):
    def test_only_the_symmetry_line_changes(self):
        pair = check.sources()
        self.assertEqual(pair["original"], Path(ENTRY).read_bytes())
        self.assertEqual(pair["control"].splitlines(keepends=True),
                         [line for line in pair["original"].splitlines(keepends=True)
                          if line.strip() != b"symmetry = [Node];"])
        self.assertNotIn(b"symmetry =", pair["control"])

    def test_optimized_python_refuses_before_collection(self):
        for script in ("check.py", "test_check.py"):
            for flags, level in ((["-O"], "0"), (["-OO"], "0"), ([], "2")):
                with self.subTest(script=script, flags=flags, level=level):
                    proc = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name(script)],
                                          env=dict(os.environ, PYTHONOPTIMIZE=level), capture_output=True)
                    self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                     (1, b"", b"corpus checks require assertions\n"))
                    print(script, flags or "PYTHONOPTIMIZE=2", "refused before collection", flush=True)


class Recurrence(unittest.TestCase):
    live = False

    @classmethod
    def setUpClass(cls):
        cls.graph, cls.cases = check.collect() if cls.live else samples()
        check.validate(cls.graph, cls.cases)
        if cls.live:
            for side, pair in cls.cases.items():
                for model, calls in pair.items():
                    stock, installed = calls["ordinary"], calls["experimental"]
                    result = installed["report"]["result"]
                    print(side, model, "ordinary", stock["exit"], stock["report"]["outcome"],
                          "experimental", installed["exit"], result["status"], result.get("receipt"), flush=True)
            print("Zero symmetry.property credit.", flush=True)

    def reject(self, cases: dict, reason: str, label: str) -> None:
        with self.assertRaisesRegex(ValueError, reason):
            check.validate(self.graph, cases)
        print("rejected", label, flush=True)

    def change(self, model: str, path: tuple, value: object, reason: str, side: str = "control") -> None:
        cases = deepcopy(self.cases)
        target = cases[side][model]
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        self.reject(cases, reason, f"{side} {model} {path} = {value}")

    def test_both_modes_are_bound_to_the_selected_source_and_model(self):
        for side in ("original", "control"):
            for mode in ("ordinary", "experimental"):
                cases = deepcopy(self.cases)
                a, b = (cases[side][model][mode] for model in (SINGLE, ACCUMULATE))
                a["report"], b["report"] = b["report"], a["report"]
                reason = "wrong ordinary target" if mode == "ordinary" else "wrong experimental envelope"
                self.reject(cases, reason, f"swapped {side} {mode} reports")
                other = "control" if side == "original" else "original"
                self.change(SINGLE, (mode, "source"), self.cases[other][SINGLE][mode]["source"], "stale source", side)
        self.change(SINGLE, ("ordinary", "command", -1), "--cache", "wrong invocation")

    def test_refusal_cannot_gain_a_grade_or_a_proof(self):
        answer = ("experimental", "report")
        self.change(SINGLE, answer + ("test_grade",), {}, "wrong experimental envelope", "original")
        self.change(ACCUMULATE, answer + ("result", "receipt"), {}, "expected symmetry refusal", "original")
        self.change(SINGLE, ("experimental", "attempts"), [{}], "expected symmetry refusal", "original")
        self.change(SINGLE, ("ordinary", "report", "outcome", "message"), "timeout", "wrong symmetry", "original")
        self.change(ACCUMULATE, ("ordinary", "exit"), 1, "wrong ordinary exit", "original")
        self.change(ACCUMULATE, ("experimental", "exit"), 0, "expected symmetry refusal", "original")

    def test_stale_request_even_with_matching_audit_and_claim(self):
        cases = deepcopy(self.cases)
        good, bad = (cases["control"][model]["experimental"] for model in (SINGLE, ACCUMULATE))
        stale = good["report"]["result"]["receipt"]["request"]
        for block in ("receipt", "temporal"):
            bad["report"]["result"][block]["request"] = stale
        for attempt in bad["attempts"]:
            attempt["request"] = stale
        self.reject(cases, "stale control request", "synchronized stale request")
        self.change(ACCUMULATE, ("experimental", "attempts", -1, "request"), stale, "attempt for another request")

    def test_audit_must_be_selected_and_complete(self):
        for model in (SINGLE, ACCUMULATE):
            audit = ("experimental", "attempts", -1)
            self.change(model, audit + ("model",), "unrelated", "attempt for another request")
            self.change(model, audit + ("statement",), "SourceStatementV11.Claim", "audit mismatch")
            self.change(model, audit + ("audit", "processes"), 0, "invalid audit process count")
            self.change(model, audit + ("replay", "processes"), True, "invalid replay process count")
            self.change(model, audit + ("route",), "orbit", "wrong selected audit")
            self.change(model, audit + ("omitted",), [["properties", 3]], "wrong selected audit")
            cases = deepcopy(self.cases)
            log = cases["control"][model]["experimental"]["attempts"]
            log.append(dict(log[-1], status="unverified", reason="timeout", statement="-"))
            self.reject(cases, "audit mismatch", f"{model} trailing timeout")

    def test_no_safety_substitute_for_the_selected_recurrence(self):
        result = ("experimental", "report", "result")
        for model in (SINGLE, ACCUMULATE):
            prop = result + ("temporal", "properties")
            self.change(model, prop, [], "wrong temporal claim")
            self.change(model, prop + (0, "open"), True, "wrong temporal claim")
            self.change(model, prop + (0, "position"), 4, "wrong temporal claim")
            self.change(model, prop + (0, "index"), False, "wrong temporal claim")
            self.change(model, result + ("receipt", "statement"), "SourceStatementV11.Claim", "wrong temporal claim")
        cases = deepcopy(self.cases)
        positive = cases["control"][SINGLE]["experimental"]
        proof = positive["report"]["result"]
        del proof["temporal"]
        proof["receipt"]["statement"] = "SourceStatementV11.Claim"
        proof.update(status="verified-projected", scope=dict(omitted=[["properties", 3]], pending=[], constraints=[]))
        positive["attempts"][-1].update(statement="SourceStatementV11.Claim", status="verified-projected",
                                        reason="projected: properties@3", omitted=[["properties", 3]])
        self.reject(cases, "recurrence not certified: projected: properties@3", "audited safety projection")
        self.change(ACCUMULATE, result + ("scope", "pending"), [["properties", 3]], "wrong temporal claim")
        self.change(ACCUMULATE, result + ("failure", "propertyFalse", "position"), 2, "wrong temporal claim")

    def test_refusal_preserves_first_reader_reason(self):
        cases = deepcopy(self.cases)
        call = cases["control"][SINGLE]["experimental"]
        call["exit"] = 15
        call["report"]["result"] = dict(status="unverified", reason="no proof", scope=None)
        call["attempts"] = [dict(status="unverified", reason=reason)
                            for reason in ("unsupported source: stop: set union", "timeout")]
        self.reject(cases, "recurrence not certified: unsupported source: stop: set union", "reader refusal")

    def test_only_a_legal_accumulation_and_repeat_can_refute(self):
        report = ("ordinary", "report")
        self.change(SINGLE, report + ("distinct",), 2, "wrong reachable states")
        self.change(SINGLE, report + ("seen_set",), "keyed", "unexpected state reduction")
        self.change(SINGLE, report + ("unchecked",), ["State::safe"], "unchecked recurrence")
        self.change(ACCUMULATE, report + ("outcome", "kind"), "invariant", "wrong recurrence failure")
        self.change(ACCUMULATE, report + ("trace", 1, "action"), "State::single", "illegal accumulation")
        self.change(ACCUMULATE, report + ("trace", 1, "state", "seen"), ["c"], "wrong singleton")
        self.change(ACCUMULATE, report + ("trace", 2, "state", "seen"), ["a", "a"], "illegal accumulation")
        self.change(ACCUMULATE, report + ("back_to",), 1, "wrong ordinary loop")
        self.change(ACCUMULATE, report + ("back_to",), 2.0, "wrong ordinary loop")
        loop = ("experimental", "report", "result", "temporal", "lasso")
        self.change(ACCUMULATE, loop + ("back",), 1, "wrong temporal claim")
        self.change(ACCUMULATE, loop + ("states", 2, "seen"), ["a"], "wrong temporal claim")
        self.change(ACCUMULATE, loop, None, "wrong temporal claim")


if __name__ == "__main__":
    if "--live" in sys.argv:
        sys.argv.remove("--live")
        Recurrence.live = True
    unittest.main()
