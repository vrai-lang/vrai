"""Exercise the unsigned checks through the binary. Only the ordinary result is a receipt."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import check as driver
from smoke import CONSENT, ROOT, check, edited, need
import two_review

CLOCK = "spock/specs/hour_clock.spock"
FAMILIES = "formal/experimental/f0/frontend/v11_twostate/controls/families.spock"


def evidence(dump: str) -> None:
    graph = json.loads(subprocess.check_output([dump, CLOCK], cwd=ROOT))
    graph["lowered"] = {}
    lean = driver.compiler()
    lib = driver.library(lean)
    with tempfile.TemporaryDirectory() as tmp:
        job = Path(tmp)
        driver.stage(job, dict(graph=graph, model="live", limit=4200, consent=True))

        def compile_one(name: str) -> None:
            try:
                seconds = driver.compile_module(lean, lib, job, name)
                print(name, seconds, "CPU seconds", flush=True)
            except driver.Refusal:
                print((job / (name + ".log")).read_text()[:3000], flush=True)
                raise

        checked = two_review.review(job, compile_one)
        need(checked["checked"] == {"3.0": "holds", "3.1": "holds"}, checked)
        original = (job / "two-cert.json").read_bytes()

        def reject(case: str, modules: dict[str, str]) -> None:
            for name, text in modules.items():
                (job / (name + ".lean")).write_text(text)
                try:
                    driver.compile_module(lean, lib, job, name)
                except driver.Refusal as error:
                    log = (job / (name + ".log")).read_text().lower()
                    need(str(error) == f"{name} failed" and "mismatch" in log, log[:1000])
                    print(case, "rejected in", name, flush=True)
                    return
            raise AssertionError(f"{case} accepted")

        # The audit must read the model again, even after successful proof compilation.
        (job / "model").write_text("hc")
        reject("AnotherModel", {"TwoAudit": (job / "TwoAudit.lean").read_text()})
        (job / "model").write_text("live")

        for name in ("MissingLast", "RepeatedFirst", "MissingArc"):
            cert = json.loads(original)
            parts = cert["properties"]["3.1"]["proofs"]
            if name == "MissingLast":
                parts.pop()
            elif name == "RepeatedFirst":
                parts[-1] = parts[0]
            else:
                parts[-1]["arcs"].pop()
            (job / "two-cert.json").write_text(json.dumps(cert))
            reject(name, two_review.replay(False, cert["properties"]))


def review(binary: str, source: str, model: str) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "review.json"
        with patch.dict(os.environ, SPOCK_SOURCE_TWO_REVIEW=str(log)):
            result = check(binary, source, model, CONSENT)
        need(result["status"] == "verified-projected", result)
        need(any(name == "properties" for name, _ in result["scope"]["omitted"]), result)
        need(log.is_file(), "no check of the omitted properties")
        report = json.loads(log.read_bytes())
        need(report["request"] == result["receipt"]["request"], report)
        need(report["model"] == model, report)
        print(report, flush=True)
        return report


def main(binary: str) -> None:
    clock = review(binary, CLOCK, "live")
    need(clock.get("reader") == "readTwo", clock)
    need(clock["checked"] == {"3.0": "holds", "3.1": "holds"}, clock)
    need(clock["unreviewed"] == [], clock)
    with tempfile.TemporaryDirectory() as tmp:
        # Change only a copy. Without fairness an infinite stutter is legal.
        src = Path(tmp) / "stopped.spock"
        src.write_text(edited(ROOT / CLOCK, "    fairness = [weakly_fair(State::next)];", ""))
        stopped = review(binary, str(src), "live")
        need(stopped["checked"] == {"2.0": "refuted", "2.1": "refuted"}, stopped)
        # Keep the same fair action, but its next state now skips one hour.
        src = Path(tmp) / "changed.spock"
        src.write_text(edited(ROOT / CLOCK, "State { hr: if self.hr != 12",
                              "State { hr: if self.hr == 5 { 7 } else if self.hr != 12"))
        skip = review(binary, str(src), "live")
        need(skip["checked"] == {"3.0": "holds", "3.1": "refuted"}, skip)
        # An older property and a binder share a setting. Keep their positions distinct.
        src = Path(tmp) / "mixed.spock"
        src.write_text(edited(ROOT / CLOCK,
                              "always(eventually(fn(s: State, next: State) { s.hc_nxt(next) && next.hr != s.hr }))",
                              "always(fn(s: State) { s.hr >= 1 })"))
        mixed = review(binary, str(src), "live")
        need(mixed["checked"] == {"3.1": "holds"} and mixed["unreviewed"] == ["3.0"], mixed)
    for model, expected in (("recurrent", ("holds", "holds")), ("intermittent", ("refuted", "holds")),
                            ("missing", ("refuted", "refuted"))):
        family = review(binary, FAMILIES, model)
        need(family.get("reader") == "readFamilyTwo", family)
        need(family["checked"] == {"3.0": expected[0], "3.1": expected[1]}, family)
    for model in ("watched", "vacant"):
        answer = review(binary, FAMILIES, model)
        need(answer["checked"] == {} and answer.get("reason") == "no matching property", answer)


if __name__ == "__main__":
    main(sys.argv[1])
