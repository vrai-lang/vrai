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
PHASES = "spock/specs/two_phase.spock"
FRAMES = "spock/examples/protocol_frames.spock"
ORDERS = "spock/examples/order_pipeline.spock"
ESCROW = "spock/examples/escrow_ghost.spock"
HARDEST = "spock/specs/die_hardest.spock"
CONSENT = "--experimental-allow-projection"
HINT = "--experimental-source-hint"
CLAIMS = ("verified-full", "verified-full-constrained", "verified-projected", "refuted")
CLOCK_SCOPE = dict(omitted=[["properties", 6]], constraints=[], pending=[])
FRAMES_SCOPE = dict(omitted=[], constraints=[["constraints", 2]], pending=[])
SLOT = {"predicateFalse": {"slot": 0}}
# The shared gate for each kind of claim. Its counts must equal the CLI's.
GATES = {"v1.1": ("V11Audit", '#eval auditRoot ``Job.verified [``F0.V11.readC] "gate"'),
         "v1.0.1": ("BoundAudit", "run_cmd auditBound ``Job.verified []")}
# Mutations of simple::five. Weak drops the conjunct that carries the
# induction. The other two change the transition.
WEAK = ("all i: Proc { self.pc[i] in {B, Done} ==> self.x[i] == 1 }", "true")
BAD_WRITE = ("self.x.update(p, 1)", "self.x.update(p, 0)")
BAD_ROUTE = ("(p + N - 1) % N", "(p + 1) % N")
BAD_HOUR = ("else { 1 }", "else { 0 }")
COUNTER = """
struct State {{ credit: Int }}
impl State {{
    action init() -> State {{ State {{ credit: 7 }} }}
    action next(self) -> State {{ Self {{ ..self, credit: {step} }} }}
    fn bounded(self) -> Bool {{ {bound} }}
    fn low(self) -> Bool {{ self.credit <= 8 }}
    fn never(self) -> Bool {{ self.credit < 0 }}
}}
model counter {{
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
    deadlock = false;
}}
"""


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
        assert proc.returncode == {"refuted": 1, "unverified": 15}.get(status, 0)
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

    def graph(self, source: str, cwd: Path = ROOT) -> dict:
        graph = json.loads(subprocess.check_output([self.dump, source], cwd=cwd))
        graph["lowered"] = {}
        return graph

    def report(self, source: str, model: str) -> dict:
        """What `spock check --json` prints, trace included."""
        proc = subprocess.run([self.binary, "check", source, "--model", model, "--json", "--no-cache"],
                              cwd=ROOT, stdout=subprocess.PIPE, timeout=60)
        return json.loads(proc.stdout)

    def job(self, name: str, source: str, model: str, cwd: Path = ROOT, propose: bool = True,
            engine: dict | None = None) -> tuple[Path, dict]:
        """Stage one job by hand, with its real proposal or with none."""
        graph = self.graph(source, cwd)
        job = self.home / "jobs" / name
        job.mkdir(parents=True)
        inputs = check.stage(job, dict(graph=graph, model=model, consent=True, limit=4200, engine=engine))
        if propose:
            check.compile_module(self.lean, self.lib, job, "Propose")
        else:
            (job / "plan.json").write_text('{"semantics":"v1.0.1"}')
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
            assert run(LOST, "one_proc", "verified-full") == dict(
                status="verified-full", engine="finite", semantics="v1.1")
        bad = run(LOST, "two_procs", "refuted")
        assert bad["states"] == 5 and bad["failure"] == SLOT and bad["semantics"] == "v1.1"
        scope = dict(omitted=[["fairness", 3], ["properties", 4], ["expect", 5]], constraints=[], pending=[])
        denied = run(FAIR, "unfair_parking", "unverified")
        assert denied["reason"] == "projection consent required" and denied["scope"] == scope
        assert run(FAIR, "unfair_parking", "verified-projected", CONSENT)["scope"] == scope
        demo = run(str(check.HERE.relative_to(ROOT) / "projected.spock"), "demo",
                   "verified-projected", CONSENT)
        assert demo["scope"] == dict(omitted=[["refines", 3]], constraints=[],
                                     pending=[[3, ["base"], ["State", "observe"]]])
        racy = run("spock/specs/increment_racy.spock", "two_threads", "verified-projected", CONSENT)
        assert racy["scope"] == dict(omitted=[["refines", 2]], constraints=[], pending=[
            [2, ["spock/specs/increment_abstract.spock#main"], ["State", "as_abstract"]]])
        # v1.0.1 could not read this model.
        run("spock/specs/increment_locked.spock", "two_threads", "verified-projected", CONSENT)
        floats = run("spock/examples/fp_drift_vs_rational.spock", "exact_rational_sum", "unverified", CONSENT)
        assert floats["reason"].startswith("unsupported source: ")
        assert run("spock/specs/lock.spock", "two_procs", "unverified", "--experimental-source-limit",
                   "1")["reason"] == "limit: state count"
        assert run(LOST, "one_proc", "unverified",
                   SPOCK_SOURCE_TIMEOUT_MS="1")["reason"] == "resource timeout"

    def sources(self) -> None:
        run, home = self.run, self.home
        mutant = run(self.mutate("mutant.spock", LOST, ("self.reg[p] + 1", "self.reg[p] + 2")),
                     "one_proc", "refuted", cwd=home)
        assert mutant["failure"] == SLOT and mutant["states"] == 3
        # Neither filenames nor the review ledger select the engine or outcome.
        shutil.copyfile(ROOT / LOST, home / "unlisted.spock")
        copied = run("unlisted.spock", "two_procs", "refuted", cwd=home)
        assert copied["failure"] == SLOT and copied["states"] == 5
        (home / "new.spock").write_text(COUNTER.format(step="self.credit", bound="self.credit == 7"))
        assert run("new.spock", "counter", "verified-full", cwd=home)["semantics"] == "v1.1"
        ledger = (ROOT / "spock/examples/stock_ledger.spock").read_text()
        (home / "credit.spock").write_text(ledger.replace("expect = invariant(State::conservation);", ""))
        lost = run("credit.spock", "lost_unit", "refuted", CONSENT, cwd=home)
        assert lost["scope"] == dict(omitted=[["inductive", 6]], constraints=[], pending=[])
        assert lost["failure"] == SLOT and lost["states"] == 3

    def engine_refusals(self) -> None:
        """No verdict on a model that `spock check` rejects, even where Lean has a proof."""
        for source, model, why in [(ORDERS, "validated_orders", "struct patterns in let"),
                                   (ORDERS, "unchecked_discount", "struct patterns in let"),
                                   (ESCROW, "conserved_escrow", "ghost fields"),
                                   (ESCROW, "leaked_fee", "ghost fields")]:
            stock = subprocess.run([self.binary, "check", source, "--model", model], cwd=ROOT, timeout=60,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            assert stock.returncode != 0 and why.encode() in stock.stdout, stock.stdout
            refused = self.run(source, model, "unverified", CONSENT)
            assert refused["reason"].startswith("engine refused: ") and why in refused["reason"]
            # Non-vacuity: without the engine's gate the Lean side does reach a verdict.
            behind = check.check(dict(graph=self.graph(source), model=model, consent=True, limit=4200))
            assert behind["status"] in CLAIMS, behind
            print(model, "behind the gate:", behind["status"], flush=True)

    def constraints(self) -> None:
        """A claim about a constrained model says so, in its status and in its statement."""
        run, home = self.run, self.home
        full = run(FRAMES, "bounded_telemetry", "verified-full-constrained")
        assert full == dict(status="verified-full-constrained", engine="finite",
                            semantics="v1.1", scope=FRAMES_SCOPE)
        drift = run(FRAMES, "unchecked_drift", "refuted", CONSENT)
        assert drift["failure"] == SLOT and drift["states"] == 3
        assert drift["scope"] == dict(FRAMES_SCOPE, omitted=[["expect", 4]])
        # The same machine with and without its constraint: two different claims.
        for name, line, status in [("free", "", "refuted"),
                                   ("held", "constraints = [State::low];", "verified-full-constrained"),
                                   ("shut", "constraints = [State::never];", "unverified")]:
            text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 9")
            (home / f"{name}.spock").write_text(text.replace("deadlock = false;", line + "deadlock = false;"))
            result = run(f"{name}.spock", "counter", status, cwd=home)
            if name == "shut":
                assert result["reason"] == "engine refused: no initial state satisfies the constraints"
        # The constraint excludes a state that breaks the invariant. Neither verdict is honest.
        text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 8")
        (home / "hidden.spock").write_text(text.replace("deadlock = false;",
                                                        "constraints = [State::low];deadlock = false;"))
        hidden = run("hidden.spock", "counter", "unverified", cwd=home)
        assert hidden["reason"].startswith("hidden: "), hidden
        # A constrained theorem cannot be published as anything else.
        job, inputs = self.job("constrained", FRAMES, "bounded_telemetry")
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full-constrained"
        packet = (job / "packet.json").read_text()
        for name, old, new, why in [
                ("dropped constraint", '[["constraints",2]]', "[]", "evidence drift"),
                ("other semantics", '"v1.1"', '"v1.0.1"', "")]:
            assert packet.count(old) == 1
            (job / "packet.json").write_text(packet.replace(old, new))
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert why in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        pending = "(SourceStatementV11.pendingOf Job.subject Job.model)"
        for name, claim in [
                ("empty slot", f"SourceStatementV11.Claim Job.subject Job.model .Full [] {pending} .safe"),
                ("other slot", "SourceStatementV11.Claim Job.subject Job.model .Full "
                               f'[("constraints", 3)] {pending} .safe'),
                ("v1.1 Full", "F0.V11.Safe Job.subject Job.model .full"),
                ("v1.0.1 Full", f"SourceDraft.Claim Job.subject Job.model .Full [] {pending} .safe")]:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {claim} := Job.verified\n")
            self.rejected(name, "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "type mismatch" in (job / "Forged.log").read_text().lower()

    def hints(self) -> None:
        """An outside certificate is replayed instead of a search, and never believed."""
        def hinted(name: str, data: object, model: str, status: str, source: str = LOST, *args: str) -> dict:
            path = self.home / f"{name}.json"
            path.write_text(data if isinstance(data, str) else json.dumps(data))
            return self.run(source, model, status, HINT, str(path), *args)

        safe, bad = (json.loads((self.job(f"hint-{m}", LOST, m)[0] / "cert.json").read_text())
                     for m in ("one_proc", "two_procs"))
        # A search of one state cannot find either, so the hint is what was replayed.
        limit = ("--experimental-source-limit", "1")
        shuffled = dict(safe, states=safe["states"][::-1])
        for name, data in (("closure", safe), ("shuffled", shuffled)):
            hinted(name, data, "one_proc", "verified-full", LOST, *limit)
        trace = hinted("trace", bad, "two_procs", "refuted", LOST, *limit)
        assert trace["states"] == 5 and trace["failure"] == SLOT
        # A hint is divided among processes like the closure of a search.
        large = json.loads((self.job("hint-large", PHASES, "three_rms")[0] / "cert.json").read_text())
        hinted("large", large, "three_rms", "verified-full", PHASES, *limit)
        states, tail = safe["states"], bad["states"]
        altered = json.loads(json.dumps(states).replace("0", "7"))
        for name, data, model in [
                ("missing state", dict(safe, states=states[1:]), "one_proc"),
                ("altered state", dict(safe, states=altered), "one_proc"),
                ("unsafe closure", dict(bad, failure=None), "two_procs"),
                ("cut trace", dict(bad, states=tail[:-1]), "two_procs"),
                ("skipped step", dict(bad, states=tail[:2] + tail[3:]), "two_procs"),
                ("early failure", dict(bad, states=tail[1:]), "two_procs"),
                ("other failure", dict(bad, failure=["deadlock"]), "two_procs"),
                ("false alarm", dict(safe, failure=["false", 0], states=states[:1]), "one_proc")]:
            assert hinted(name, data, model, "unverified")["reason"] == "hint rejected: no proof"
        for name, data, why in [
                ("model", dict(safe, model="two_procs"), "another model"),
                ("policy", dict(safe, policy="canonical-finite/1"), "certificate policy"),
                ("empty", dict(safe, states=[]), "no states"),
                ("shape", dict(safe, states=["x"]), "value"),
                ("syntax", "{", "EOF"), ("null", "null", "not an object")]:
            reason = hinted(name, data, "one_proc", "unverified")["reason"]
            assert reason.startswith("hint rejected: ") and why in reason, reason
        # The certificate of a model with constraints, and the engine's own report, work the same way.
        framed = json.loads((self.job("hint-frames", FRAMES, "bounded_telemetry")[0] / "cert.json").read_text())
        hinted("framed", framed, "bounded_telemetry", "verified-full-constrained", FRAMES, *limit)
        assert hinted("unframed", dict(framed, states=framed["states"][1:]), "bounded_telemetry",
                      "unverified", FRAMES)["reason"] == "hint rejected: no proof"
        report = self.report(LOST, "two_procs")
        assert hinted("report", report, "two_procs", "refuted", LOST, *limit)["states"] == 5
        for name, trace in [("cut report", report["trace"][:-1]), ("empty report", []),
                            ("skipped report", report["trace"][:1] + report["trace"][2:])]:
            assert hinted(name, dict(report, trace=trace), "two_procs", "unverified")["reason"].startswith(
                "hint rejected: ")
        assert hinted("behind", dict(safe, model="validated_orders"), "validated_orders", "unverified",
                      ORDERS)["reason"].startswith("engine refused: ")

    def engine_traces(self) -> None:
        """The engine's trace is only a proposal. Lean replays it, or searches as if it had none."""
        # The search alone gives up on this model.
        graph, model = self.graph(HARDEST), "five_three_three"
        ask = lambda engine, limit=300: check.check(  # noqa: E731
            dict(graph=graph, model=model, consent=True, limit=limit, engine=engine))
        assert ask(None)["reason"] == "limit: state count"
        found = self.run(HARDEST, model, "refuted", "--experimental-source-limit", "300")
        assert found["failure"] == SLOT and found["states"] == 12
        report = self.report(HARDEST, model)
        assert ask(report) == found
        # The engine's verdict is not read. Only a real trace counts.
        assert ask(dict(trace=report["trace"], outcome=dict(kind="ok"))) == found
        steps = report["trace"]
        for name, trace in [("cut", steps[:-1]), ("skipped", steps[:3] + steps[4:]), ("headless", steps[1:]),
                            ("empty", []), ("shapeless", [dict(state=7)])]:
            assert ask(dict(report, trace=trace))["reason"] == "limit: state count", name
            print("engine trace", name, "ignored", flush=True)
        # Skip the proposal's own check. The kernel must reject the same cut trace.
        job, inputs = self.job("engine-forged", HARDEST, model, engine=report)
        cert = json.loads((job / "cert.json").read_text())
        (job / "cert.json").write_text(json.dumps(dict(cert, states=cert["states"][:3] + cert["states"][4:])))
        self.rejected("forged engine trace", "Verify failed", check.prove, self.lean, self.lib, job, inputs)
        assert "(kernel)" in (job / "Verify.log").read_text()

    def symbolic(self) -> None:
        run, home = self.run, self.home
        assert run(SIMPLE, "five", "verified-full") == dict(
            status="verified-full", engine="induction", semantics="v1.0.1")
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

        # With 5001 states the ledger is past any budget of replay, so a rule takes over.
        stock = self.mutate("stock.spock", "spock/examples/stock_ledger.spock",
                            ("const STOCK = 2;", "const STOCK = 5000;"))
        large = run(stock, "conserved", "verified-projected", CONSENT, cwd=home)
        assert large["engine"] == "induction" and large["semantics"] == "v1.0.1"
        small = run("spock/examples/stock_ledger.spock", "conserved", "verified-projected", CONSENT)
        assert small["engine"] == "finite" and small["semantics"] == "v1.1"

        # Non-vacuity. A mutant never keeps the conclusion of the original.
        weak = self.mutate("weak.spock", SIMPLE, WEAK)
        # Replay decides this one: its 723 states are safe, only the induction is lost.
        assert run(weak, "five", "unverified", "--experimental-source-limit", "512",
                   cwd=home)["reason"] == "limit: state count"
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
            verify = (check.HERE / "Symbolic.lean").read_text()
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
            # v1.1 reads `types` by the expected type. The linker refuses the rest.
            if name in names.REFUSED and name != "types":
                refused = self.run(source, "shared", "unverified", CONSENT, cwd=self.home)
                assert refused["reason"].startswith("unsupported source: ")
            else:
                self.run(source, "shared", "refuted" if unsafe else "verified-full", cwd=self.home)

    def boundary(self) -> None:
        jobs = {}
        for source, model in [(LOST, "one_proc"), (LOST, "two_procs"), (FAIR, "unfair_parking"),
                              (SIMPLE, "five"), (CLOCK, "mc"), (FRAMES, "bounded_telemetry"),
                              (FRAMES, "unchecked_drift")]:
            job, inputs = self.job(model, source, model)
            jobs[model] = job
            check.prove(self.lean, self.lib, job, inputs)
            check.inspect_job(self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            print(model, log.strip(), flush=True)
            assert log.count("(0 banned)") == 2 and "legacy 0/0, search 0/0" in log
            module, gate = GATES[json.loads((job / "packet.json").read_text())["semantics"]]
            (job / "Gate.lean").write_text(f"import Verify\nimport {module}\n{gate}\n")
            check.compile_module(self.lean, self.lib, job, "Gate")
            count = r"Job.verified: \d+ constants .*"
            assert re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log)

        for attack, source, original, donor, files, edit, why in [
                ("altered", LOST, "two_procs", "two_procs", ["packet"], dict(failure=None), "evidence drift"),
                ("recounted", LOST, "two_procs", "two_procs", ["packet"], dict(states=4), "evidence drift"),
                ("crossed", LOST, "one_proc", "two_procs", ["packet", "cert"], {}, "type mismatch"),
                ("unshown", LOST, "two_procs", "two_procs", ["cert"], dict(states=[]), "type mismatch"),
                ("relabeled", SIMPLE, "five", "five", ["packet"], dict(strategy="timer"), "evidence drift"),
                ("renamed", SIMPLE, "five", "five", ["packet"], dict(semantics="v1.1"), "cert.json")]:
            job, inputs = self.job(attack, source, original)
            shutil.copyfile(jobs[donor] / "Verify.olean", job / "Verify.olean")
            for name in files:
                data = json.loads((jobs[donor] / f"{name}.json").read_bytes())
                (job / f"{name}.json").write_text(json.dumps(dict(data, **edit), separators=(",", ":")))
            self.rejected(attack, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert why in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()
            assert not (job / "audited.json").exists()

    def parts(self) -> None:
        """A divided closure must cover every state."""
        source, model = "spock/specs/barrier.spock", "six"

        def divided(name: str, **edit: list) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model)
            plan = json.loads((job / "plan.json").read_bytes())
            (job / "plan.json").write_text(json.dumps(dict(plan, ms=4 * check.PART_SECONDS / check.KERNEL_RATE)))
            cert = json.loads((job / "cert.json").read_bytes())
            (job / "cert.json").write_text(json.dumps(dict(cert, **edit)))
            return job, inputs

        job, inputs = divided("divided")
        states = json.loads((job / "cert.json").read_bytes())["states"]
        check.prove(self.lean, self.lib, job, inputs)
        assert len(list(job.glob("Part*.olean"))) == 4
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-projected"
        # Without its last part the same certificate has no conclusion.
        verify = (job / "Verify.lean").read_text()
        (job / "Verify.lean").write_text(verify.replace("import Part11\n", ""))
        (job / "Verify.olean").unlink()
        self.rejected("missing part", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        # A closure without its last state has an unmatched successor.
        job, inputs = divided("truncated", states=states[:-1])
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            assert re.fullmatch(r"(Subject|Part\d+) failed", str(error)), error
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
        groups = [exercise.hints, exercise.boundary, exercise.constraints, exercise.engine_refusals,
                  exercise.engine_traces, exercise.symbolic, exercise.outcomes, exercise.sources, exercise.shared_names, exercise.parts]
        # Groups share only the sealed library. The drift control needs it idle.
        with ThreadPoolExecutor(5) as pool:
            for group in [pool.submit(g) for g in groups]:
                group.result()
        exercise.cache()
    print("all controls passed")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("exercise requires assertions")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
