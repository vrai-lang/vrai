"""End-to-end proof_only tests for a trusted experimental installation."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import coverage_cases
from driver import require
from driver_report import report_for
from finite_cases import SPECS, variants
from induction_control import control, later_start, message_controls, parametric_control, table_controls
from signed_cases import fixtures


def expect(actual: object, expected: object) -> None:
    if actual != expected:
        raise ValueError(f"expected {expected!r}, observed {actual!r}")


def contains(text: str, part: str) -> None:
    require(part in text, f"expected {part!r} in {text!r}")


def check(cli: Path, source: Path, model: str, exit_code: int, *options: str,
          strategy: str = "auto") -> dict:
    flag = "--experimental-certify" + ("" if strategy == "auto" else "=" + strategy)
    proc = subprocess.run([cli, "check", source, "--model", model, flag, *options],
                          capture_output=True)
    result = report_for(proc.stdout, proc.returncode, source.name, model, strategy)
    if proc.returncode != exit_code:
        raise RuntimeError(f"{source}/{model}: {proc.returncode}: {result.get('error')}")
    print(source.name, model, result.get("strategy"), result["verdict"], result["wall_ms"], flush=True)
    return result


def filtered_fixture(out: Path, predicate: str) -> Path:
    source = (SPECS / "lost_update.spock").read_text()
    path = out / "filtered.spock"
    path.write_text(source.replace("    fn terminated",
                                  f"    fn admits(self) -> Bool {{ {predicate} }}\n\n    fn terminated")
                    .replace("    deadlock = false;",
                             "    deadlock = false;\n    constraints = [State::admits];"))
    return path


def filtered_cases(cli: Path, out: Path) -> None:
    capped = check(cli, SPECS / "fifo.spock", "three_messages", 15)
    expect(capped["evidence"]["conclusion"]["status"], "inconclusive")
    expect(capped["retry_skipped"], "constraints")
    safe = check(cli, filtered_fixture(out, "self.x == 0"), "one_proc", 0)
    expect(len(safe["artifact"]["evidence"]["closure"]["states"]), 2)
    expect(safe["verification"][0]["phase"], "FilteredVerify")
    expect([m["status"] for m in safe["evidence"]["mandatory"] if m["subject"] == "constraints"],
           ["established"])
    source = filtered_fixture(out, "self.x <= 2")
    failure = check(cli, source, "two_procs", 1)
    expect(failure["evidence"]["claims"][0]["status"], "refuted")
    artifact = failure["artifact"]
    witness = out / "filtered.json"
    witness.write_text(json.dumps(artifact))
    check(cli, source, "two_procs", 1, "--witness", str(witness))
    # This trace still refutes the plain model but ends outside the selected constraint.
    excluded = filtered_fixture(out, "exists p: Proc { self.pc[p] != Done }")
    withheld = check(cli, excluded, "two_procs", 15)
    contains(withheld["evidence"]["conclusion"]["obligation"], "excluded successor")
    original = artifact["surface"]
    artifact["surface"] = json.loads(subprocess.check_output(
        [cli.parent / "proof-only" / "surface_ast_dump", excluded.name], cwd=out))
    witness.write_text(json.dumps(artifact))
    check(cli, excluded, "two_procs", 150, "--witness", str(witness))
    source = filtered_fixture(out, "self.x <= 2")
    artifact["surface"] = original
    del artifact["evidence"]["failure"]["trace"][1]
    witness.write_text(json.dumps(artifact))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    for predicate, reason in [
        ("self.x > 0", "no admitted initial"),
        ("1 / self.x == 1", "initial constraint fault"),
    ]:
        result = check(cli, filtered_fixture(out, predicate), "two_procs", 15)
        contains(result["evidence"]["conclusion"]["obligation"], reason)


def finite_cases(cli: Path, out: Path) -> None:
    for bound in (False, True):
        bins = check(cli, coverage_cases.helper_choice(out, 1, bound=bound), "bins", 0)
        expect(len(bins["artifact"]["evidence"]["closure"]["states"]), 4)
        overfull = check(cli, coverage_cases.helper_choice(out, 2, bound=bound), "bins", 1)
        expect(overfull["evidence"]["conclusion"]["failure"], "generated")
        expect(len(overfull["artifact"]["evidence"]["failure"]["trace"]), 3)
        require(not any(row["status"] == "refuted" for row in overfull["evidence"]["claims"]),
                "a range violation refuted the user invariant")
    forward = check(cli, coverage_cases.helper_choice(out, 1, forward=True), "bins", 15)
    expect(forward["evidence"]["conclusion"]["status"], "unsupported")
    token = check(cli, coverage_cases.scalar_helper(out, False), "token", 0)
    expect(len(token["artifact"]["evidence"]["closure"]["states"]), 2)
    bad_arg = check(cli, coverage_cases.scalar_helper(out, True), "token", 1)
    expect(bad_arg["evidence"]["conclusion"]["failure"], "stepFault")
    expect(len(bad_arg["artifact"]["evidence"]["failure"]["trace"]), 1)
    for atom in (True, False):
        locked = check(cli, coverage_cases.guarded_spread(out, atom=atom, lock=True), "meter", 0)
        expect(len(locked["artifact"]["evidence"]["closure"]["states"]), 2)
    overflow = check(cli, coverage_cases.guarded_spread(out, atom=True, lock=False), "meter", 1)
    expect(overflow["evidence"]["conclusion"]["failure"], "stepFault")
    expect(len(overflow["artifact"]["evidence"]["failure"]["trace"]), 2)
    check(cli, coverage_cases.ordered(out), "wire", 0)
    safe = check(cli, coverage_cases.naturals(out, 1, 0), "credits", 0)
    expect(len(safe["artifact"]["evidence"]["closure"]["states"]), 2)
    bad_write = check(cli, coverage_cases.naturals(out, 2, 0), "credits", 1)
    expect(bad_write["evidence"]["conclusion"]["failure"], "stepFault")
    bad_arg = check(cli, coverage_cases.naturals(out, 1, 1), "credits", 1)
    expect(bad_arg["evidence"]["conclusion"]["failure"], {"predicateFault": {"slot": 0}})
    starts = check(cli, coverage_cases.starts(out), "bounded", 0)
    expect(len(starts["artifact"]["evidence"]["closure"]["states"]), 4)
    panel = coverage_cases.choices(out)
    complete = check(cli, panel, "panel", 0)
    expect(len(complete["artifact"]["evidence"]["closure"]["states"]), 8)
    noisy = check(cli, panel, "noisy", 1)
    expect(noisy["evidence"]["claims"][0]["status"], "refuted")
    expect(len(noisy["artifact"]["evidence"]["failure"]["trace"]), 2)
    source = SPECS / "lost_update.spock"
    safe = check(cli, source, "one_proc", 0)
    expect(safe["evidence"]["method"], "finite_closure")
    expect(len(safe["artifact"]["evidence"]["closure"]["states"]), 3)
    fail = check(cli, source, "two_procs", 1)
    expect(fail["evidence"]["claims"][0]["status"], "refuted")
    expect(len(fail["attempts"]), 1)
    trace = fail["artifact"]["evidence"]["failure"]["trace"]
    expect(len(trace), 5)
    witness = out / "trace.json"
    witness.write_text(json.dumps(fail["artifact"]))
    replay = check(cli, source, "two_procs", 1, "--witness", str(witness))
    expect(replay["strategy"], "replay")
    expect(replay["evidence"]["conclusion"], fail["evidence"]["conclusion"])
    require(replay["invocation"] != fail["invocation"], "invocation reused")
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    del trace[1]
    witness.write_text(json.dumps(fail["artifact"]))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    witness.write_text(json.dumps(safe["artifact"]))
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    limited = check(cli, source, "one_proc", 15, "--max-distinct", "1")
    expect(limited["evidence"]["conclusion"]["status"], "inconclusive")
    expect(limited["retry_skipped"], "finite only")
    filtered_cases(cli, out)
    variants(out)
    for name, model, why in [
        ("bounds", "three_data", "generated"),
        ("blocked", "one_proc", "deadlock"),
        ("overflow", "one_proc", "stepFault"),
        ("mixed", "one_proc", {"predicateFault": {"slot": 1}}),
    ]:
        result = check(cli, out / f"{name}.spock", model, 1)
        report = result["evidence"]
        expect(report["conclusion"]["failure"], why)
        require(not any(row["status"] == "refuted" for row in report["claims"]),
                "a mandatory violation refuted a user claim")


def family_path(surface: dict, model: str, plan: dict) -> dict:
    # The M7 data use chronological writes and sum tags. Propose full
    # states. The kernel independently checks all starts, edges and slots.
    def tag(path: list) -> dict:
        value = {"flag": {"b": False}}
        for bit in reversed(path):
            value = {"inr" if bit else "inl": {"v": value}}
        return value

    def state(rows: list) -> dict:
        return {"map": {"entries": [[{"atom": {"id": i}}, tag(p)]
                                   for i, p in enumerate(rows)]}}

    size = plan["size"]
    rows = [plan["initial"]] * size
    path = [state(rows)]
    for index, label in plan["writes"]:
        rows[index] = label
        path.append(state(rows))
    reason = dict(invariant=dict(owner="State", member="consistent", occurrence=0, slot=0))
    return dict(surface=surface, selection=model, carrier="RM", size=size,
                evidence=dict(failure=dict(reason=reason, trace=path[::-1])))


def induction_cases(cli: Path, out: Path) -> None:
    for mode in ("exchange", "repeat"):
        exchange = check(cli, coverage_cases.range_writes(out, mode), "slots", 0)
        expect(exchange["evidence"]["method"], "induction")
    overwritten = check(cli, coverage_cases.range_writes(out, "overwrite"), "slots", 15)
    expect(overwritten["evidence"]["conclusion"]["status"], "inconclusive")
    contains(overwritten["evidence"]["conclusion"]["obligation"], "InductionSafety")
    balanced = check(cli, coverage_cases.arithmetic(out, "safe"), "budget", 0)
    expect(balanced["evidence"]["method"], "induction")
    quota = Path(__file__).resolve().parent / "fixtures" / "quota.spock"
    expect(check(cli, quota, "quota", 0)["evidence"]["method"], "induction")
    for mode in ("negative", "overflow", "guard"):
        partial = check(cli, coverage_cases.arithmetic(out, mode), "budget", 15)
        expect(partial["evidence"]["conclusion"]["status"], "inconclusive")
        contains(partial["evidence"]["conclusion"]["obligation"], "InductionSafety")
    product = check(cli, coverage_cases.arithmetic(out, "product"), "budget", 15)
    expect(product["evidence"]["conclusion"]["status"], "unsupported")
    contains(product["attempts"][0]["diagnostic"], "one closed factor")
    ports = check(cli, coverage_cases.family(out), "bus", 0, "--family", "Port")
    expect(ports["evidence"]["method"], "parametric_induction")
    for kind in ("method", "function", "parameter"):
        collision = check(cli, coverage_cases.family(out, kind), "bus", 15, "--family", "Port")
        expect(collision["evidence"]["conclusion"]["status"], "unsupported")
        contains(collision["attempts"][0]["diagnostic"], "family label conflicts")
    pool = check(cli, coverage_cases.fixed(out), "pool", 0)
    expect(pool["evidence"]["method"], "induction")
    lost = SPECS / "lost_update.spock"
    store = SPECS / "key_value_store.spock"
    commit = SPECS / "tcommit.spock"
    fixtures(lost, out)
    aux = out / "aux.spock"
    strengthened = (out / "strong.spock").read_text().replace(
        "[State::no_lost_update, State::phases]",
        "[State::no_lost_update];\n    inductive = [State::phases]")
    aux.write_text(strengthened)
    answer = check(cli, aux, "one_proc", 0)
    expect(answer["strategy"], "inductive")
    expect([a["selection_reason"] for a in answer["attempts"]], ["explicit strengthening"])
    expect(answer["artifact"]["subject"]["inductive"], [["State", "phases"]])
    expect(len(answer["evidence"]["claims"]), 1)
    aux.write_text(strengthened.replace("inductive = [State::phases]",
                                        "inductive = [State::terminated]"))
    failed = check(cli, aux, "one_proc", 15)
    expect(failed["evidence"]["conclusion"]["obligation"],
           "initialization: start[0] slot 1 inductive[0] State::terminated is false")
    weak = check(cli, lost, "one_proc", 15, strategy="inductive")
    contains(weak["evidence"]["conclusion"]["obligation"], "InductionSafety")
    check(cli, store, "small", 0, strategy="inductive")
    automatic = check(cli, store, "small", 0)
    expect([r["status"] for r in automatic["attempts"]], ["inconclusive", "safe"])
    expect(automatic["evidence"]["method"], "induction")
    control(store, out / "no_open.spock")
    opened = check(cli, out / "no_open.spock", "small", 15, strategy="inductive")
    contains(opened["evidence"]["conclusion"]["obligation"], "InductionAdvance")
    fixed = check(cli, commit, "three_rms", 0, strategy="inductive")
    expect(fixed["evidence"]["method"], "induction")
    family = check(cli, commit, "three_rms", 0, "--family", "RM")
    expect(family["evidence"]["method"], "parametric_induction")
    expect(family["artifact"]["subject"]["anchor"], 3)
    refused = check(cli, commit, "three_rms", 15, "--family", "Proc")
    expect(refused["evidence"]["conclusion"]["status"], "unsupported")
    abort_guard_cases(cli, out, commit)


def abort_guard_cases(cli: Path, out: Path, commit: Path, expected_surface: dict | None = None) -> None:
    """Replay the same proposed path against the edited and original protocols."""
    out = out.resolve(strict=True)
    parametric_control(commit, out)
    mutant = check(cli, out / "mutant.spock", "three_rms", 15, "--family", "RM")
    contains(mutant["evidence"]["conclusion"]["obligation"], "ParametricStep")
    plan = json.loads((out / "witness.json").read_text())
    path = out / "family.json"
    for source, expected in [(out / "mutant.spock", 1), (commit, 150)]:
        sample = check(cli, source, "three_rms", 1 if expected == 1 else 0, strategy="finite")
        if source == commit and expected_surface is not None:
            expect(sample["artifact"]["surface"], expected_surface)
        data = family_path(sample["artifact"]["surface"], "three_rms", plan)
        path.write_text(json.dumps(data))
        answer = check(cli, source, "three_rms", expected, "--family", "RM", "--witness", str(path))
        if expected == 1:
            expect(answer["evidence"]["conclusion"]["size"], 2)
            expect(answer["evidence"]["method"], "replay")
        data["size"] = 0
        path.write_text(json.dumps(data))
        check(cli, source, "three_rms", 150, "--family", "RM", "--witness", str(path))


def regressions(cli: Path, out: Path) -> None:
    variants(out)
    for model, source, count in [
        ("three_data", SPECS / "channel.spock", 12),
        ("three_data", SPECS / "asynch_interface.spock", 12),
        ("five", SPECS / "simple.spock", 723),
        ("five", out / "smaller.spock", 51),
        ("three_data", out / "domain.spock", 8),
    ]:
        result = check(cli, source, model, 0)
        expect(len(result["artifact"]["evidence"]["closure"]["states"]), count)
    for model, source, slot in [
        ("three_disks", "hanoi.spock", 1),
        ("three_each", "missionaries_and_cannibals.spock", 0),
    ]:
        result = check(cli, SPECS / source, model, 1)
        expect(result["evidence"]["conclusion"]["slot"], slot)
    cap = check(cli, SPECS / "kvstore.spock", "three_keys", 15)
    expect([r["status"] for r in cap["attempts"]], ["inconclusive", "unsupported"])
    expect(cap["strategy"], "finite")
    contains(cap["evidence"]["conclusion"]["obligation"], "1024")

    fixtures(SPECS / "lost_update.spock", out)
    table_controls(SPECS / "simple.spock", out)
    message_controls(SPECS / "nbacc_ray97.spock", out)
    later_start(SPECS / "asynch_interface.spock", out / "later.spock")
    family = check(cli, out / "later.spock", "three_data", 15, "--family", "RM")
    expect(family["evidence"]["conclusion"]["status"], "unsupported")
    contains(family["evidence"]["conclusion"]["reason"], "sole atom carrier")
    indicator = Path(__file__).resolve().parent / "fixtures" / "indicator.spock"
    for model in ("boolean", "direct", "comparison", "explicit"):
        answer = check(cli, indicator, model, 0, strategy="inductive")
        expect(answer["evidence"]["method"], "induction")
    guarded = indicator.with_name("guarded.spock")
    checked = check(cli, guarded, "guarded", 0, strategy="inductive")
    expect(checked["evidence"]["method"], "induction")
    open_goal = check(cli, guarded, "exposed", 15, strategy="inductive")
    contains(open_goal["evidence"]["conclusion"]["obligation"], "InductionSafety")
    fault = check(cli, guarded, "exposed", 1)
    expect(fault["evidence"]["conclusion"]["status"], "required_violation")
    expect(fault["evidence"]["conclusion"]["failure"], "stepFault")
    expect(len(fault["artifact"]["evidence"]["failure"]["trace"]), 1)
    for model, source in [
        ("three_data", SPECS / "channel.spock"),
        ("five", SPECS / "simple.spock"),
        ("eight", SPECS / "simple_regular.spock"),
        ("two", out / "receipt.spock"),
    ]:
        result = check(cli, source, model, 0, strategy="inductive")
        expect(result["evidence"]["method"], "induction")
    for model, source, phase in [
        ("three_data", "later.spock",
         "initialization: start[1] slot 1 invariants[0] State::initially_zero is false"),
        ("five", "missing.spock", "InductionSafety"),
        ("one_proc", "overflow.spock", "InductionSafety"),
        ("two", "unsent.spock", "InductionAdvance"),
    ]:
        result = check(cli, out / source, model, 15, strategy="inductive")
        contains(result["evidence"]["conclusion"]["obligation"], phase)


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as root:
        finite_cases(Path(sys.argv[1]).resolve(), Path(root))
        induction_cases(Path(sys.argv[1]).resolve(), Path(root))
        regressions(Path(sys.argv[1]).resolve(), Path(root))
