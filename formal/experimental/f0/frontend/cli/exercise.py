"""Exercise an opt-in binary and attack the boundary between the two Lean reads."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

import check

ROOT = check.HERE.parents[4]
LOST = "spock/specs/lost_update.spock"
FAIR = "spock/specs/fair_recovery.spock"
CONSENT = "--experimental-allow-projection"


def exercise(binary: Path, dump: Path, home: Path) -> None:
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["HOME"] = str(home)
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]

    def run(source: str, model: str, status: str, *args: str, cwd: Path = ROOT) -> dict:
        start = perf_counter()
        proc = subprocess.run([binary, "check", source, "--model", model,
                               "--experimental-source-certificate", *args],
                              cwd=cwd, stdout=subprocess.PIPE, timeout=300)
        record = json.loads(proc.stdout)
        result = record.pop("result")
        print(f"{model} {perf_counter() - start:.3f}s", result, flush=True)
        assert record == dict(model=model, experimental=True, unsigned=True)
        assert result["status"] == status
        assert proc.returncode == {"verified-full": 0, "verified-projected": 0,
                                   "refuted": 1, "unverified": 15}[status]
        if status == "unverified":
            assert set(result) == {"status", "reason", "scope"}
        return result

    for _ in range(2):
        assert run(LOST, "one_proc", "verified-full")["engine"] == "finite"
    bad = run(LOST, "two_procs", "refuted")
    assert bad["states"] == 5 and bad["failure"] == {"predicateFalse": {"slot": 0}}
    scope = dict(omitted=[["fairness", 3], ["properties", 4], ["expect", 5]], pending=[])
    denied = run(FAIR, "unfair_parking", "unverified")
    assert denied["reason"] == "projection consent required" and denied["scope"] == scope
    fair = run(FAIR, "unfair_parking", "verified-projected", CONSENT)
    assert fair["scope"] == scope and fair["engine"] == "induction"
    demo = run(str(check.HERE.relative_to(ROOT) / "projected.spock"), "demo",
               "verified-projected", CONSENT)
    assert demo["scope"] == dict(omitted=[["refines", 3]], pending=[[3, ["base"], ["State", "observe"]]])
    racy = run("spock/specs/increment_racy.spock", "two_threads", "verified-projected", CONSENT)
    assert racy["scope"] == dict(omitted=[["refines", 2]], pending=[
        [2, ["spock/specs/increment_abstract.spock#main"], ["State", "as_abstract"]]])
    unsupported = run("spock/specs/increment_locked.spock", "two_threads", "unverified", CONSENT)
    assert unsupported["reason"] == "unsupported source"
    assert run(LOST, "one_proc", "unverified", "--experimental-source-limit", "1")["reason"] == "limit: state count"
    (home / "mutant.spock").write_text((ROOT / LOST).read_text().replace("self.reg[p] + 1", "self.reg[p] + 2"))
    mutant = run("mutant.spock", "one_proc", "refuted", cwd=home)
    assert mutant["failure"] == bad["failure"] and mutant["states"] == 3

    restricted = (ROOT / LOST).read_text().replace(
        "deadlock = false;", "constraints = [State::terminated]; deadlock = false;")
    (home / "restricted.spock").write_text(restricted)
    assert run("restricted.spock", "one_proc", "unverified", CONSENT,
               cwd=home)["reason"] == "unsupported source"

    for stem, model in [("two_phase_handshake", "mc"), ("hour_clock", "hc"),
                        ("asynch_interface", "three_data"), ("tcommit", "three_rms")]:
        assert run(f"spock/specs/{stem}.spock", model, "verified-full")["engine"] == "induction"

    # Neither filenames nor the review ledger select the engine or outcome.
    shutil.copyfile(ROOT / LOST, home / "unlisted.spock")
    assert run("unlisted.spock", "two_procs", "refuted", cwd=home) == bad
    (home / "new.spock").write_text("""
struct State { credit: Int }
impl State {
    action init() -> State { State { credit: 7 } }
    action next(self) -> State { Self { ..self, credit: self.credit } }
    fn unchanged(self) -> Bool { self.credit == 7 }
}
model unfamiliar_credit {
    init = State::init;
    next = State::next;
    invariants = [State::unchanged];
    deadlock = false;
}
""")
    run("new.spock", "unfamiliar_credit", "verified-full", cwd=home)
    # The false induction candidate must not obscure a real counterexample.
    ledger = (ROOT / "spock/examples/stock_ledger.spock").read_text()
    (home / "credit.spock").write_text(ledger.replace("expect = invariant(State::conservation);", ""))
    lost = run("credit.spock", "lost_unit", "refuted", CONSENT, cwd=home)
    assert lost["scope"] == dict(omitted=[["inductive", 6]], pending=[])
    assert lost["failure"] == bad["failure"] and lost["states"] == 3
    os.environ["SPOCK_SOURCE_TIMEOUT_MS"] = "1"
    assert run(LOST, "one_proc", "unverified")["reason"] == "resource timeout"
    del os.environ["SPOCK_SOURCE_TIMEOUT_MS"]

    lean = check.compiler()
    lib = check.library(lean)
    assert lib.resolve().is_relative_to(home.resolve())
    requests = {}
    for source, model in [(LOST, "one_proc"), (LOST, "two_procs"), (FAIR, "unfair_parking")]:
        graph = json.loads(subprocess.check_output([dump, source], cwd=ROOT))
        graph["lowered"] = {}
        job = home / model
        job.mkdir()
        requests[model] = dict(graph=graph, model=model, consent=source == FAIR, limit=512)
        inputs = check.stage(job, requests[model])
        check.compile_module(lean, lib, job, "Propose")
        check.compile_module(lean, lib, job, "Verify")
        check.inspect_job(lean, lib, job, inputs)
        log = (job / "Audit.log").read_text()
        print(model, log.strip())
        assert log.count("(0 banned)") == 2

    for attack in ("altered", "crossed"):
        job = home / attack
        job.mkdir()
        original = home / "one_proc"
        inputs = check.stage(job, requests["one_proc"])
        donor = original if attack == "altered" else home / "two_procs"
        shutil.copyfile(donor / "Verify.olean", job / "Verify.olean")
        shutil.copyfile(donor / "packet.json", job / "packet.json")
        shutil.copyfile(donor / "candidate.json", job / "candidate.json")
        if attack == "altered":
            packet = json.loads((job / "packet.json").read_bytes())
            packet["witness"] = None
            (job / "packet.json").write_text(json.dumps(packet, separators=(",", ":")))
        try:
            check.inspect_job(lean, lib, job, inputs)
        except check.Refusal as error:
            assert str(error) == "Audit failed"
            assert "evidence drift" in (job / "Audit.log").read_text()
            print(attack, error)
        else:
            raise AssertionError(attack)

    with (lib / "Canonical.olean").open("ab") as cached:
        cached.write(b"drift")
    assert run(LOST, "one_proc", "unverified")["reason"] == "stale cache"
    # A separate empty cache measures cold refutation too.
    os.environ["HOME"] = str(home / "cold-refutation")
    assert run(LOST, "two_procs", "refuted") == bad
    assert not list(home.rglob("verified.json"))


if __name__ == "__main__":
    if not __debug__:
        sys.exit("exercise requires assertions")
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp))
