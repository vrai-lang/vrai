"""Exercise an opt-in binary and attack the boundary between the Lean phases."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

import check

sys.path.insert(0, str(check.HERE.parent / "canonical"))
import names  # noqa: E402 - share the canonical reader's controls.

ROOT = check.HERE.parents[4]
LOST = "spock/specs/lost_update.spock"
FAIR = "spock/specs/fair_recovery.spock"
SIMPLE = "spock/specs/simple.spock"
CLOCK = "spock/specs/real_time_hour_clock.spock"
CONSENT = "--experimental-allow-projection"
CLOCK_SCOPE = dict(omitted=[["properties", 6]], pending=[])
# Mutations of simple::five. Weak drops the conjunct that carries the
# induction. The other two change the transition.
WEAK = ("all i: Proc { self.pc[i] in {B, Done} ==> self.x[i] == 1 }", "true")
BAD_WRITE = ("self.x.update(p, 1)", "self.x.update(p, 0)")
BAD_ROUTE = ("(p + N - 1) % N", "(p + 1) % N")
BAD_HOUR = ("else { 1 }", "else { 0 }")


class Exercise:
    def __init__(self, binary: Path, dump: Path, home: Path) -> None:
        self.binary, self.dump, self.home = binary, dump, home
        self.lean = check.compiler()
        self.lib = check.library(self.lean)
        assert self.lib.resolve().is_relative_to(home.resolve())

    def run(self, source: str, model: str, status: str, *args: str, cwd: Path = ROOT, **env: str) -> dict:
        start = perf_counter()
        proc = subprocess.run([self.binary, "check", source, "--model", model,
                               "--experimental-source-certificate", *args],
                              cwd=cwd, env=dict(os.environ, **env), stdout=subprocess.PIPE, timeout=300)
        record = json.loads(proc.stdout)
        result = record.pop("result")
        print(f"{source} {model} {perf_counter() - start:.3f}s", result, flush=True)
        assert record == dict(model=model, experimental=True, unsigned=True)
        assert result["status"] == status
        assert proc.returncode == {"verified-full": 0, "verified-projected": 0,
                                   "refuted": 1, "unverified": 15}[status]
        if status == "unverified":
            assert set(result) == {"status", "reason", "scope"}
        return result

    def mutate(self, name: str, source: str, *edits: tuple[str, str]) -> str:
        text = (ROOT / source).read_text()
        for old, new in edits:
            assert text.count(old) == 1, old
            text = text.replace(old, new)
        (self.home / name).write_text(text)
        return name

    def job(self, name: str, source: str, model: str, cwd: Path = ROOT, propose: bool = True) -> tuple[Path, dict]:
        """Stage one job by hand, with its real proposal or with none."""
        graph = json.loads(subprocess.check_output([self.dump, source], cwd=cwd))
        graph["lowered"] = {}
        job = self.home / "jobs" / name
        job.mkdir(parents=True)
        inputs = check.stage(job, dict(graph=graph, model=model, consent=True, limit=512))
        if propose:
            check.compile_module(self.lean, self.lib, job, "Propose")
        else:
            (job / "candidate.json").write_text("null")
            (job / "slots.json").write_text("[]")
        return job, inputs

    def rejected(self, name: str, reason: str, step, *args) -> str:
        """Require the refusal itself, not merely a failing process."""
        try:
            step(*args)
        except check.Refusal as error:
            assert str(error) == reason, (name, error)
            print(name, "rejected:", error, flush=True)
            return reason
        raise AssertionError(name)

    def outcomes(self) -> None:
        run = self.run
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
        assert run(LOST, "one_proc", "unverified", "--experimental-source-limit",
                   "1")["reason"] == "limit: state count"
        assert run(LOST, "one_proc", "unverified",
                   SPOCK_SOURCE_TIMEOUT_MS="1")["reason"] == "resource timeout"

    def sources(self) -> None:
        run, home = self.run, self.home
        slot = {"predicateFalse": {"slot": 0}}
        mutant = run(self.mutate("mutant.spock", LOST, ("self.reg[p] + 1", "self.reg[p] + 2")),
                     "one_proc", "refuted", cwd=home)
        assert mutant["failure"] == slot and mutant["states"] == 3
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
        copied = run("unlisted.spock", "two_procs", "refuted", cwd=home)
        assert copied["failure"] == slot and copied["states"] == 5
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
        assert lost["failure"] == slot and lost["states"] == 3

    def symbolic(self) -> None:
        run, home = self.run, self.home
        assert run(SIMPLE, "five", "verified-full") == dict(status="verified-full", engine="induction")
        # The limit is below both closures, so neither can be an enumeration.
        for limit in ("1", "20"):
            assert run(SIMPLE, "five", "verified-full", "--experimental-source-limit",
                       limit)["engine"] == "induction"
        denied = run(CLOCK, "mc", "unverified")
        assert denied["reason"] == "projection consent required" and denied["scope"] == CLOCK_SCOPE
        clock = run(CLOCK, "mc", "verified-projected", CONSENT, "--experimental-source-limit", "20")
        assert clock["scope"] == CLOCK_SCOPE and clock["engine"] == "induction"
        # A larger instance of the same rule needs no new Lean.
        eight = self.mutate("eight.spock", SIMPLE, ("const N = 5;", "const N = 8;"))
        assert run(eight, "five", "verified-full", cwd=home)["engine"] == "induction"

        # Non-vacuity. A mutant never keeps the conclusion of the original.
        weak = self.mutate("weak.spock", SIMPLE, WEAK)
        assert run(weak, "five", "unverified", cwd=home)["reason"] == "limit: state count"
        write = self.mutate("bad_write.spock", SIMPLE, BAD_WRITE)
        refuted = run(write, "five", "refuted", cwd=home)
        assert refuted["failure"] == {"predicateFalse": {"slot": 2}} and refuted["states"] == 2
        hour = run(self.mutate("bad_hour.spock", CLOCK, BAD_HOUR), "mc", "refuted", CONSENT, cwd=home)
        assert hour["failure"] == {"predicateFalse": {"slot": 0}} and hour["scope"] == CLOCK_SCOPE
        # Bypass selection and aim the symbolic rule at the mutants. The
        # unchanged source must pass in the same harness.
        route = self.mutate("bad_route.spock", SIMPLE, BAD_ROUTE)
        for name, source, model, rule, cwd in [
                ("sound", SIMPLE, "five", "scatter", ROOT), ("weak", weak, "five", "scatter", home),
                ("bad_write", write, "five", "scatter", home), ("bad_route", route, "five", "scatter", home),
                ("sound_hour", CLOCK, "mc", "timer", ROOT),
                ("bad_hour", "bad_hour.spock", "mc", "timer", home)]:
            job, _ = self.job(f"forced-{name}", source, model, cwd, propose=False)
            verify = "".join((check.HERE / f"{n}.lean").read_text() for n in ("Subject", "Verify"))
            assert verify.count("proveSelected context bound") == 1
            (job / "Verify.lean").write_text(verify.replace(
                "proveSelected context bound", f"prove_{rule} context bound"))
            if name.startswith("sound"):
                check.compile_module(self.lean, self.lib, job, "Verify")
                print(name, "accepted", flush=True)
            else:
                self.rejected(f"forced {name}", "Verify failed",
                              check.compile_module, self.lean, self.lib, job, "Verify")
                log = (job / "Verify.log").read_text()
                # The kernel, not a tactic, must refuse the mutated equation itself.
                term = "Scatter.checks" if name == "weak" else "SourceSem.step"
                argument = log.split("argument has type")[1].split("but function has type")[0]
                assert "error: (kernel) application type mismatch" in log and term in argument, log
                assert not (job / "Verify.olean").exists()

    def shared_names(self) -> None:
        """A name shared by two declarations gets the engine's verdict or none."""
        names.write(self.home)
        for name in names.sources():
            source = f"names/{name}.spock"
            engine = subprocess.run([self.binary, "check", source, "--model", "shared"], cwd=self.home,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            unsafe = b"invariant State::inv is violated" in engine.stdout
            assert unsafe == (name in names.UNSAFE) == (engine.returncode != 0), engine.stdout
            if name in names.REFUSED:
                refused = self.run(source, "shared", "unverified", CONSENT, cwd=self.home)
                assert refused["reason"] == "unsupported source"
            else:
                self.run(source, "shared", "refuted" if unsafe else "verified-full", cwd=self.home)

    def boundary(self) -> None:
        jobs = {}
        for source, model in [(LOST, "one_proc"), (LOST, "two_procs"), (FAIR, "unfair_parking"),
                              (SIMPLE, "five"), (CLOCK, "mc")]:
            job, inputs = self.job(model, source, model)
            jobs[model] = job
            check.prove(self.lean, self.lib, job, inputs)
            check.inspect_job(self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            print(model, log.strip(), flush=True)
            assert log.count("(0 banned)") == 2
            # The shared gate must agree with the CLI's single walk.
            (job / "Gate.lean").write_text("import Verify\nimport BoundAudit\nrun_cmd auditBound ``Job.verified []\n")
            check.compile_module(self.lean, self.lib, job, "Gate")
            count = r"Job.verified: \d+ constants .*"
            assert re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log)

        for attack, source, original, donor in [("altered", LOST, "one_proc", "one_proc"),
                                                ("crossed", LOST, "one_proc", "two_procs"),
                                                ("relabeled", SIMPLE, "five", "five")]:
            job, inputs = self.job(attack, source, original)
            for name in ("Verify.olean", "packet.json", "candidate.json"):
                shutil.copyfile(jobs[donor] / name, job / name)
            if attack != "crossed":
                packet = json.loads((job / "packet.json").read_bytes())
                packet.update(dict(witness=None) if attack == "altered" else dict(strategy="timer"))
                (job / "packet.json").write_text(json.dumps(packet, separators=(",", ":")))
            self.rejected(attack, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert "evidence drift" in (job / "Audit.log").read_text()

    def slices(self) -> None:
        """A sliced closure must cover every state exactly once."""
        source, model = "spock/specs/barrier.spock", "six"
        job, inputs = self.job("sliced", source, model)
        check.prove(self.lean, self.lib, job, inputs)
        parts = sorted(job.glob("Slice*.olean"))
        assert len(parts) == 4
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-projected"
        # Without its last slice the same candidate has no conclusion.
        verify = (job / "Verify.lean").read_text()
        last = max(int(p.stem[5:]) for p in parts)
        (job / "Verify.lean").write_text(verify.replace(f"import Slice{last}\n", ""))
        (job / "Verify.olean").unlink()
        self.rejected("missing slice", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        # A closure without its last state has an unmatched successor.
        job, inputs = self.job("truncated", source, model)
        witness = json.loads((job / "candidate.json").read_bytes())
        witness["states"].pop()
        (job / "candidate.json").write_text(json.dumps(witness))
        slots = json.loads((job / "slots.json").read_bytes())
        (job / "slots.json").write_text(json.dumps(slots[:-1]))
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            assert re.fullmatch(r"Slice\d+ failed", str(error)), error
            print("truncated closure rejected:", error, flush=True)
        else:
            raise AssertionError("truncated closure")

    def cache(self) -> None:
        with (self.lib / "Canonical.olean").open("ab") as cached:
            cached.write(b"drift")
        assert self.run(LOST, "one_proc", "unverified")["reason"] == "stale cache"
        # A separate empty cache measures cold refutation too.
        assert self.run(LOST, "two_procs", "refuted", HOME=str(self.home / "cold-refutation"))["states"] == 5
        assert not list(self.home.rglob("verified.json"))


def main(binary: Path, dump: Path) -> None:
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["HOME"] = tmp
        exercise = Exercise(binary, dump, Path(tmp))
        groups = [exercise.outcomes, exercise.sources, exercise.symbolic, exercise.shared_names,
                  exercise.boundary, exercise.slices]
        # Groups share only the sealed library. The drift control needs it idle.
        with ThreadPoolExecutor(3) as pool:
            for group in [pool.submit(g) for g in groups]:
                group.result()
        exercise.cache()
    print("all controls passed")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("exercise requires assertions")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
