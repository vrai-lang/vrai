"""End-to-end proof and refusal cases for the experimental command."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[5]
SPECS = ROOT / "spock/specs"
EXAMPLES = ROOT / "spock/examples"


def need(condition: bool, detail: object = "") -> None:
    """Enforce a check even under PYTHONOPTIMIZE=2 (`python3 -OO`)."""
    if not condition:
        raise SystemExit(f"check failed: {detail}" if detail != "" else "check failed")


def main(binary: Path, group: str = "") -> None:
    def prove(source: Path, model: str, *vary: str, exit_code: int = 0, backend: str = "kernel",
              costs: Path | None = None) -> dict:
        before = source.read_bytes()
        args = [binary, "prove", source, "--local", "--json", "--model", model, "--backend", backend]
        for axis in vary:
            args.extend(["--vary", axis])
        env = dict(os.environ, SPOCK_SOURCE_COSTS=str(costs)) if costs else None
        out = subprocess.run(args, capture_output=True, text=True, env=env)
        need(before == source.read_bytes(), source)
        need(out.returncode == exit_code, (args, out.returncode, out.stdout, out.stderr))
        row = json.loads(out.stdout)
        need(row["backend"] == backend and row["model"] == model, row)
        need(row["corpus_credit"] is False, row)
        need(row["proved_scope"] == (row["scope"] if exit_code == 0 else None), row)
        if exit_code == 0:
            need(row["status"] == "proved" and len(row["request"]) == 64, row)
            need(row["checked"] == row["requested"] and row["checked"], row)
        print(source.stem, model, row["varying"], row["scope"], row["method"], row["omissions"], row["status"], flush=True)
        return row

    if group in ("", "recurrence"):
        source = Path(__file__).resolve().parents[1] / "v11_recurrence/controls.spock"
        for model, premise in (("finished", "witnessed"), ("separate", "impossible"),
                               ("implicit_idle", "unknown"), ("siblings", "unknown")):
            partial = model == "siblings"
            row = prove(source, model, exit_code=15 if partial else 0)
            result = row["result"]
            proof = row.get("conditional_recurrence")
            need(proof == result["conditional_recurrence"] == result["receipt"]["conditional_recurrence"], row)
            need(row["request"] == result["receipt"]["request"] == result["confined"]["request"], row)
            need(result["receipt"]["statement"] == "RecurrenceStatementV11.Claim", row)
            need(proof["condition"] == "each-guard-eventually-always" and proof["premise"] == premise, row)
            closed = [(e["position"], e["index"]) for e in result["confined"]["properties"] if not e["open"]]
            need(closed == [(proof["position"], proof["index"])] and proof["index"] == 0, row)
            if partial:
                need(row["status"] == "incomplete" and result["confined"]["properties"][1]["open"], row)
                need({item.split("@")[0] for item in row["omissions"]} == {"properties", "fairness"}, row)
            else:
                need(result["status"] == "verified-full-constrained" and not row["omissions"], row)

        # The human headline must qualify the proof even if the user never reads the JSON below it.
        text = subprocess.run([binary, "prove", source, "--model", "separate", "--local", "--backend", "kernel"],
                              capture_output=True, text=True, check=True).stdout.splitlines()[0]
        need("constrained implication" in text and "each binding" in text and "impossible" in text, text)

        for model in ("common", "stutter", "raw", "blocked", "trapped", "bad_goal", "malformed_guard"):
            row = prove(source, model, exit_code=15)
            need(row["status"] == "incomplete" and "conditional_recurrence" not in row, row)
            result = row["result"]
            # The fallback certifies safety. Neither the property nor fairness is settled.
            need(result["status"] == "verified-projected", row)
            need("conditional_recurrence" not in result and "conditional_recurrence" not in result["receipt"], row)
            need({item.split("@")[0] for item in row["omissions"]} == {"properties", "fairness"}, row)
        if group:
            return

    if group in ("", "bounds"):
        # Spock evaluates each range bound as a constant in 64 bits, whatever varies and whatever is reached.
        plain = """const N: Nat;
type P;
type Unused = 0..=(6 - 1);
const LOW: (0 - 2)..=0 = 0;
fn last() -> Int { 9223372036854775807 }
struct S { x: 0..=(1 * 1) }
impl S {
    action init() -> S { S { x: 0 } }
    action next(self) -> S { any i: 0..=(2 - 1) { S { x: i } } }
    fn ok(self) -> Bool { all i: (last() - 1)..=last() { i > self.x } }
}
model m {
    type P = {a, b};
    const N = 1;
    init = S::init;
    next = S::next;
    invariants = [S::ok];
}
"""
        keyed = """type P;
const LOW: (0 - 2)..=0 = 0;
struct S { flags: Map<P, Bool> }
impl S {
    action init() -> S { S { flags: { p -> false for p: P } } }
    action next(self) -> S { self }
    fn ok(self) -> Bool { true }
}
model m {
    type P = {a, b};
    init = S::init;
    next = S::next;
    invariants = [S::ok];
}
"""
        counted = (keyed.replace("type P;", "const N: Nat;").replace("type P = {a, b};", "const N = 1;")
                   .replace("Map<P, Bool>", "Map<0..N, Bool>").replace("p: P", "p: 0..N")
                   .replace("fn ok(", "fn moves(self, after: S) -> Bool { true }\n    fn ok(")
                   .replace("[S::ok];", "[S::ok];\n    step_properties = [S::moves];"))
        top = "9223372036854775807"
        # The step would give the field a value that is no Int.
        free = (plain.replace("x: 0..=(1 * 1)", "x: Int")
                .replace("{ i > self.x }", "{ i >= 0 && (self.x < 2 || self.x > i) }"))
        for name, text, axis, method, edits in (
            ("value", free, "N=0..=0", "induction", (("0..=(2 - 1)", f"({top} + 1)..=({top} + 1)"),)),
            ("number", plain, "N=0..=2", "induction", (
                ("(last() - 1)..=last()", "(last() + 1)..=(last() + 1)"),
                ("0..=(1 * 1)", f"0..=({top} + 1)"),
                ("0..=(1 * 1)", f"0..=(({top} + 1) - {top})"),
                ("0..=(1 * 1)", f"(-{top} - 2)..=1"),
                ("0..=(1 * 1)", f"0..=(-(-{top} - 1))"),
                ("0..=(1 * 1)", "0..=(10000000000 * 10000000000)"),
                ("0..=(6 - 1)", f"0..=({top} + 1)"),
                ("all i: (last() - 1)..=last() { i > self.x }",
                 f"if self.x == 7 {{ all i: ({top} + 1)..=({top} + 1) {{ i < 0 }} }} else {{ true }}"))),
            ("atoms", keyed, "P", "symbolic-preservation", (
                ("(0 - 2)..=0", f"0..=({top} + 1)"), ("(0 - 2)..=0", f"(-{top} - 2)..=0"))),
            ("count", counted, "N=1..=2", "symbolic-preservation", (("(0 - 2)..=0", f"0..=({top} + 1)"),)),
        ):
            with tempfile.TemporaryDirectory() as temp:
                source = Path(temp) / f"{name}.spock"
                source.write_text(text)
                row = prove(source, "m", axis)
                need(row["method"] == method and not row["omissions"], row)
                for old, new in edits:
                    need(text.count(old) == 1, old)
                    source.write_text(text.replace(old, new))
                    run = subprocess.run([binary, "check", source, "--model", "m", "--json", "--no-cache"],
                                         capture_output=True, text=True, timeout=60)
                    outcome = json.loads(run.stdout)["outcome"]
                    need(outcome["kind"] == "error" and "integer overflow" in outcome["message"], outcome)
                    refused = prove(source, "m", axis, exit_code=15)
                    need(not refused["checked"] and "range bound overflow" in refused["result"]["reason"], refused)
        if group:
            return

    if group in ("", "counterexamples"):
        for filename, model, position in (("retry_delivery", "scheduler_can_refuse", 3),
                                          ("recovery_routes", "recovery_not_inevitable", 2)):
            with tempfile.TemporaryDirectory() as temp:
                costs = Path(temp) / "attempts.jsonl"
                row = prove(EXAMPLES / f"{filename}.spock", model, exit_code=1, costs=costs)
                need(row["status"] == "refuted" and row["method"] == "finite", row)
                need(row["result"]["failure"] == {"propertyFalse": {"position": position, "index": 0}}, row)
                attempts = [json.loads(line) for line in costs.read_text().splitlines()]
                need(any(a["status"] == "refuted" and a["request"] == row["request"] for a in attempts), attempts)
                need(all(a["route"] != "proposed" for a in attempts), attempts)
        if group:
            return

    if group != "sets":
        backup = SPECS / "two_phase_btm.spock"
        projected = prove(backup, "three_rms", "RM", exit_code=15)
        need(projected["scope"] == "every" and projected["status"] == "incomplete", projected)
        need(projected["method"] == "cutoff-enumeration" and projected["omissions"] == ["fairness@6"], projected)
        need(set(projected["checked"]) == {"fault freedom", "deadlock freedom", "State::consistency"}, projected)
        result = projected["result"]
        print(result["detail"], result["cpu_seconds"], "CPU s,", result["peak_mb"], "MB", flush=True)
        need(result["detail"] == "cutoff-enumeration (bound=2)", projected)
        need(result["cpu_seconds"] <= 600 and result["peak_mb"] <= 8000, projected)
        with tempfile.TemporaryDirectory() as temp:
            broken = Path(temp) / "unguarded.spock"
            text = backup.read_text()
            condition = "require self.tm_state == Commit;"
            need(text.count(condition) == 1, backup)
            broken.write_text(text.replace(condition, "require true;"))
            run = subprocess.run([binary, "check", broken, "--model", "three_rms", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"]["kind"] == "invariant", report)
            need(report["outcome"]["name"] == "State::consistency" and report["trace"], report)
            refused = prove(broken, "three_rms", "RM", exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)
            need("one-worker views do not suffice with 2 atoms" in refused["result"]["reason"], refused)
        stages = Path(__file__).resolve().parents[1] / "v11_family/controls/stages.spock"
        tickets = stages.with_name("tickets.spock")
        meeting = stages.with_name("meeting.spock")
        reservations = stages.with_name("seats.spock")
        gates = stages.with_name("gates.spock")

        def pair_failure(source: Path, model: str, axis: str, invariant: str, guard: str, weakened: str,
                         expected: str = "one-worker views do not suffice with 2 atoms") -> None:
            with tempfile.TemporaryDirectory() as temp:
                broken = Path(temp) / "unguarded.spock"
                text = source.read_text()
                need(text.count(guard) == 1, source)
                broken.write_text(text.replace(guard, weakened).replace("{r1, r2, r3}", "{r1, r2}"))
                run = subprocess.run([binary, "check", broken, "--model", model, "--json", "--no-cache"],
                                     capture_output=True, text=True, timeout=60)
                report = json.loads(run.stdout)
                need(run.returncode == 1 and report["outcome"]["kind"] == "invariant", report)
                need(report["outcome"]["name"] == f"State::{invariant}" and report["trace"], report)
                refused = prove(broken, model, axis, exit_code=15)
                need(refused["scope"] == "every" and not refused["checked"], refused)
                need(expected in refused["result"]["reason"], refused)

        for source, model, axis, anchor, invariant, guard, weakened, bound, *reason in (
            (SPECS / "two_phase.spock", "three_rms", "RM", "3", "consistent",
             " && all rm: RM { rm in self.tm_prepared }", "", 2),
            (stages, "queue", "Job", "2", "issued_first", "require j in self.issued;",
             "require exists k: Job { k in self.issued };", 1),
            (stages.with_name("delivery.spock"), "delivery", "Recipient", "2", "recorded", "self.deliver(r)",
             "any other: Recipient { Self { ..self, notices: self.notices | "
             "{Delivered { priority: true, to: other }}, done: self.done.update(r, 1) } }", 1),
            (stages.with_name("permission.spock"), "hall", "Door", "2", "authorized", "require d in self.permitted;",
             "require exists other: Door { other in self.permitted };", 1),
            (meeting, "council", "Desk", "3", "one_speaker",
             "require !exists other: Desk { other in self.reserved };", "", 3),
            (stages.with_name("relay.spock"), "relay", "Channel", "2", "certified",
             "valid: self.tested[c]", "valid: self.tested[dest]", 3),
            (stages.with_name("palette.spock"), "batch", "Station", "2", "certified",
             "require Base in colors;", "require Base in colors || exists j: Station { self.ready[j] && j != i };", 1),
            (stages.with_name("access.spock"), "access", "User", "2", "authorized",
             "require i in (self.requests & self.approvals);",
             "require i in self.requests && exists j: User { j in self.approvals };", 1),
            (stages.with_name("badges.spock"), "badges", "Terminal", "2", "authorized",
             "require !self.issued[t].is_empty();", "require exists j: Terminal { !self.issued[j].is_empty() };", 1),
            (stages.with_name("kits.spock"), "kits", "Workshop", "2", "equipped",
             "require Hammer in self.kits[w];", "require exists j: Workshop { Hammer in self.kits[j] };", 1),
            (stages.with_name("bins.spock"), "bins", "Node", "2", "clear",
             "require {self.bins[n] for n: Node}.flatten().is_empty();", "require exists n: Node { self.bins[n].is_empty() };", 1),
            (stages.with_name("leases.spock"), "leases", "Station", "2", "exclusive",
             "require self.requested[p] <= self.spare() & {Print};", "require self.requested[p] <= {Print};", 2),
            (reservations, "seats", "Person", "2", "exclusive",
             "require self.requested <= self.free();", "require self.requested <= {Desk, Booth};", 2),
            (stages.with_name("facility.spock"), "facility", "Worker", "2", "occupied",
             "inside: self.inside.update(w, {})", "inside: self.inside.update(w, {}), open: false", 1),
            (tickets, "tickets", "Ticket", "2", "opened_first", "any t in self.opened {",
             "any t: Ticket { require exists u: Ticket { u in self.opened };", 2),
            (stages.with_name("screening.spock"), "screening", "Visitor", "2", "screened",
             "require !(v in self.rejected);", "require exists u: Visitor { !(u in self.rejected) };", 1),
            (stages.with_name("admissions.spock"), "admissions", "Holder", "2", "scanned",
             "require i == j;", "require true;", 3),
            (stages.with_name("stamps.spock"), "stamps", "Holder", "2", "scanned",
             "require i == j;", "require true;", 3),
            (stages.with_name("snapshots.spock"), "snapshots", "Holder", "2", "current",
             "require i == j;", "require true;", 3),
            (stages.with_name("ceilings.spock"), "ceilings", "Holder", "2", "respects_limit",
             "require self.ceiling[j] >= 1;", "require self.ceiling[i] >= 1;", 3),
            (stages.with_name("training.spock"), "training", "Worker", "2", "recorded",
             "require i == j;", "require true;", 3),
            (stages.with_name("checkoffs.spock"), "checkoffs", "Worker", "2", "complete",
             "require i == j;", "require true;", 3),
            (stages.with_name("passes.spock"), "issued", "Worker", "2", "issued",
             "require i == j;", "require true;", 3),
            (stages.with_name("rosters.spock"), "rosters", "Worker", "2", "ready",
             "require i == j;", "require true;", 3),
            (stages.with_name("tags.spock"), "tags", "Worker", "2", "unique",
             "t.0 == k && t.1 == i", "t.0 == k", 4),
            (stages.with_name("clerks.spock"), "clerks", "Worker", "2", "vacant",
             "require i == j;", "require true;", 4),
            # Two workers over seven fixed desks give 16,384 possible
            # assignments. The replay keeps only the empty assignment.
            (stages.with_name("clerks.spock"), "office", "Worker", "2", "cleared",
             "require i == j;", "require true;", 3),
            (stages.with_name("ranks.spock"), "ranks", "Worker", "2", "clearance",
             "require i == j;", "require true;", 5),
            (stages.with_name("levels.spock"), "levels", "Worker", "2", "clearance",
             "require i == j;", "require true;", 5),
            # After adjournment, two speakers may coexist only in the
            # second model. It needs pairs that retain the session field.
            (stages.with_name("floor.spock"), "floor", "Candidate", "2", "one_speaker",
             "if all d: Candidate", "if exists d: Candidate", 2),
            (stages.with_name("floor.spock"), "discussion", "Candidate", "2", "one_speaker",
             "if all d: Candidate", "if exists d: Candidate", 3),
            (stages.with_name("election.spock"), "election", "Worker", "2", "unique",
             "} else {\n            self", "} else {\n            Self { ..self, flags: self.flags.update(w, 1) }", 2),
            (stages.with_name("election.spock"), "nomination", "Worker", "2", "unique",
             "require all q: Worker", "require exists q: Worker", 2),
            (stages.with_name("box_office.spock"), "box_office", "Customer", "2", "honored",
             "require self.holder.is_empty();", "require self.waiting.is_empty();", 1),
            (stages.with_name("poll.spock"), "poll", "Member", "2", "unanimous",
             "require all m: Member { self.votes[m] == Yes };",
             "require exists m: Member { self.votes[m] == Yes };", 2),
            (stages.with_name("posters.spock"), "posters", "Artist", "2", "complete",
             "require self.sealed[a];", "require exists other: Artist { self.sealed[other] };", 1),
            (stages.with_name("assembly.spock"), "assembly", "Worker", "2", "complete",
             "require self.arrived == {w for w: Worker};", "require !self.arrived.is_empty();", 2),
            (stages.with_name("stations.spock"), "stations", "Station", "2", "aligned",
             "require i == j;", "require true;", 3),
            (stages.with_name("registry.spock"), "registry", "Worker", "2", "complete",
             "require self.ready == {w for w: Worker};", "require !self.ready.is_empty();", 1),
            (stages.with_name("seals.spock"), "seals", "Worker", "2", "confirmed",
             "require i == j;", "require true;", 3),
            (stages.with_name("roll.spock"), "release", "Worker", "2", "confirmed",
             "require self.ready == {w for w: Worker};",
             "require !self.ready.is_empty() && self.ready != {w for w: Worker};", 1),
            (stages.with_name("bands.spock"), "bands", "Worker", "2", "returned",
             "require i == j;", "require true;", 3),
            (stages.with_name("doors.spock"), "doors", "Guard", "2", "cleared",
             "require self.open[d] && self.clearance[g];",
             "require self.open[d] && exists h: Guard { self.clearance[h] };", 2),
            (stages.with_name("clearances.spock"), "clearances", "Employee", "2", "cleared",
             "require !(exists c: Code { !(c in self.certs[i]) });",
             "require exists j: Employee { all c: Code { c in self.certs[j] } };", 1),
            (stages.with_name("teams.spock"), "teams", "Worker", "2", "on_duty",
             "require d in team && i in self.signed[d];",
             "require d in team && exists j: Worker { j in self.signed[d] };", 2),
            (stages.with_name("riders.spock"), "riders", "Rider", "2", "valid",
             "require i == j;", "require true;", 3),
            (stages.with_name("panel.spock"), "panel", "Inspector", "2", "isolated",
             "require all i: Inspector { !self.sealed[i] };",
             "require exists i: Inspector { !self.sealed[i] };", 2),
            (stages.with_name("tokens.spock"), "tokens", "Operator", "2", "qualified",
             "require self.trained[i];", "require exists j: Operator { self.trained[j] };", 1),
            (stages.with_name("ports.spock"), "ports", "Port", "2", "permitted",
             "require self.permission[p] == grant;", "require exists q: Port { self.permission[q] == grant };", 2),
            (stages.with_name("invitations.spock"), "invitations", "Guest", "2", "invited_first",
             "require i in self.invited;", "require exists j: Guest { j in self.invited };", 2),
            (stages.with_name("inspections.spock"), "inspections", "Train", "2", "inspected",
             "require !(exists c: Checkpoint { !(c in self.passed[t]) });",
             "require exists u: Train { all c: Checkpoint { c in self.passed[u] } };", 2),
            (stages.with_name("dispatch.spock"), "dispatch", "Responder", "2", "one_recipient",
             "require i in self.radio;", "require exists j: Responder { j in self.radio };", 3),
            (gates, "gates", "Gate", "2", "prepared",
             "require self.ready[g];", "require exists h: Gate { self.ready[h] };", 2),
            (stages.with_name("switches.spock"), "switches", "Switch", "2", "interlocked",
             "require self.latched[i];", "require exists j: Switch { self.latched[j] };", 2),
            (stages.with_name("worker_inspections.spock"), "inspections", "Worker", "2", "inspected",
             "require self.pending == clear() && self.passed[i];",
             "require self.pending == clear() && exists j: Worker { self.passed[j] };", 2),
            (stages.with_name("catalog.spock"), "catalog", "Editor", "2", "recorded",
             "require self.verified[i];", "require exists j: Editor { self.verified[j] };", 2),
            (stages.with_name("reports.spock"), "reports", "Member", "2", "complete",
             "require self.report[i] != blank();", "require exists j: Member { self.report[j] != blank() };", 1),
            (stages.with_name("filings.spock"), "filings", "Clerk", "2", "authorized",
             "require self.registered[i];", "require exists j: Clerk { self.registered[j] };", 2),
            (stages.with_name("relays.spock"), "relays", "Relay", "2", "agree",
             "sent: self.sent.update(i, true),", "sent: { j -> true for j: Relay },", 1),
            (stages.with_name("roster.spock"), "roster", "Worker", "2", "admission",
             "require self.invited[w];", "require exists v: Worker { self.invited[v] };", 1),
            (stages.with_name("parcels.spock"), "parcels", "Courier", "2", "collected_first",
             "require c in self.collected;", "require exists d: Courier { d in self.collected };", 1),
            (stages.with_name("readings.spock"), "readings", "Node", "2", "ready",
             "require self.connected[n];", "require exists m: Node { self.connected[m] };", 1),
            (stages.with_name("shifts.spock"), "shifts", "Operator", "2", "qualified",
             "require i in self.trained && i in self.licensed;",
             "require i in self.trained && exists j: Operator { j in self.licensed };", 1),
            (stages.with_name("handoff_leases.spock"), "leases", "Client", "2", "exclusive",
             "require r == w;", "require true;", 4),
            (stages.with_name("renewals.spock"), "renewals", "Client", "2", "exclusive",
             "require r == w;", "require true;", 4),
            (stages.with_name("sessions.spock"), "sessions", "Pilot", "2", "recorded",
             "require i == j;", "require true;", 4),
            (stages.with_name("confirmations.spock"), "confirmations", "Member", "2", "consistent",
             "require i == j;", "require true;", 3),
            (stages.with_name("shipments.spock"), "shipments", "Parcel", "2", "complete",
             "require i == j;", "require true;", 3),
            (stages.with_name("signals.spock"), "signals", "Port", "2", "synchronized",
             "require !self.send;", "require !self.send || i != j;", 3),
            (stages.with_name("scanners.spock"), "scanners", "Scanner", "2", "marked",
             "require i == j;", "require true;", 3),
            (stages.with_name("voyages.spock"), "voyages", "Sailor", "2", "signed_by_captain",
             "require i == j;", "require true;", 4),
            (stages.with_name("archives.spock"), "archives", "Article", "2", "available",
             "require i == j;", "require true;", 3),
            (stages.with_name("notices.spock"), "notices", "Reader", "2", "announced",
             "require i == j;", "require true;", 3),
            (stages.with_name("captains.spock"), "captains", "Crew", "2", "qualified",
             "require self.trained[i];", "require exists j: Crew { self.trained[j] };", 3,
             "the grouped checks with stored atoms did not close"),
            (stages.with_name("manifests.spock"), "manifests", "Crate", "2", "labeled",
             "require self.label[i] == self.declared[i];",
             "require exists j: Crate { self.label[j] == self.declared[j] };", 1),
            (stages.with_name("duty.spock"), "duty", "Worker", "2", "trained_on_duty",
             "require self.trained[i];", "require exists j: Worker { self.trained[j] };", 4,
             "the grouped checks with stored atoms did not close"),
            (stages.with_name("boarding.spock"), "boarding", "Passenger", "2", "ticketed",
             "require i == j;", "require true;", 3),
            (stages.with_name("lines.spock"), "lines", "Line", "2", "registered",
             "require i == j && i in", "require i in", 3),
            (stages.with_name("displays.spock"), "displays", "Screen", "2", "current",
             "require i == j && self.shown[i] != self.pending[i];",
             "require self.shown[i] != self.pending[i];", 3),
            (stages.with_name("heating.spock"), "heating", "Room", "2", "applied",
             "require i == j && self.actual[i] != self.desired[i];",
             "require self.actual[i] != self.desired[i];", 3),
            (stages.with_name("records.spock"), "records", "Clerk", "2", "recorded",
             "require i == j;", "require true;", 3),
            (stages.with_name("issued_gates.spock"), "gates", "Gate", "2", "accounted",
             "require g == h;", "require true;", 3),
            (stages.with_name("lamps.spock"), "lamps", "Crossing", "2", "paired",
             "require i == j;", "require true;", 3),
        ):
            row = prove(source, model, axis)
            need(row["scope"] == "every" and row["method"] == "cutoff-enumeration", row)
            need(row["varying"][0]["anchor"] == anchor and row["varying"][0]["domain"] == "1..", row)
            need(set(row["checked"]) == {"fault freedom", "deadlock freedom", f"State::{invariant}"}, row)
            need(not row["omissions"] and row["result"]["detail"] == f"cutoff-enumeration (bound={bound})", row)
            print(row["result"]["detail"], row["result"]["cpu_seconds"], "CPU s,", row["result"]["peak_mb"], "MB", flush=True)
            need(row["result"]["cpu_seconds"] <= 600 and row["result"]["peak_mb"] <= 8000, row)
            pair_failure(source, model, axis, invariant, guard, weakened, *reason)
        # Changing the source field or intersecting with the singleton can
        # change the membership of a second user.
        access = stages.with_name("access.spock")
        pair_failure(access, "access", "User", "authorized",
                     "grants: self.grants - {i}", "grants: self.requests - {i}")
        pair_failure(access, "access", "User", "authorized",
                     "approvals: self.approvals - {i}", "approvals: self.approvals & {i}")
        # The worker filter needs fewer atoms for a bad transition than
        # for the capacity test. A third signup must still be rejected.
        signup = stages.with_name("signup.spock")
        closed = prove(signup, "signup", "Worker")
        need(closed["scope"] == "every" and not closed["omissions"], closed)
        need(set(closed["checked"]) == {"fault freedom", "deadlock freedom", "State::capacity"}, closed)
        need(closed["result"]["detail"] == "cutoff-enumeration (bound=3)", closed)
        need(closed["result"]["cpu_seconds"] <= 600 and closed["result"]["peak_mb"] <= 8000, closed)
        with tempfile.TemporaryDirectory() as temp:
            opened = Path(temp) / "opened.spock"
            opened.write_text(signup.read_text().replace("accepting: false", "accepting: true"))
            run = subprocess.run([binary, "check", opened, "--model", "signup", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"]["kind"] == "invariant", report)
            need(report["outcome"]["name"] == "State::capacity" and len(report["trace"]) >= 4, report)
            refused = prove(opened, "signup", "Worker", exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)
            need("one-worker views do not suffice with 3 atoms" in refused["result"]["reason"], refused)
        # A decisive right operand suffices for true disjunctions and
        # false conjunctions, provided that the first test is total.
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "short.spock"
            bands = stages.with_name("bands.spock").read_text()
            band_guard = "exists k in 0..=self.ceiling { all w: Worker { self.level[w] < k } }"
            need(bands.count(band_guard) == 1, bands)
            for expr in (
                "all w: Worker { self.level[w] == 1 } || exists w: Worker { self.level[w] == 0 }",
                "!(exists w: Worker { self.level[w] in {0, 1} } && !exists w: Worker { self.level[w] == 0 })",
            ):
                source.write_text(bands.replace(band_guard, expr))
                short = prove(source, "bands", "Worker")
                need(short["result"]["detail"] == "cutoff-enumeration (bound=4)", short)
                need(short["result"]["cpu_seconds"] <= 600 and short["result"]["peak_mb"] <= 8000, short)
        # A second mark, the left operand before a successful right
        # operand, and the first of two range bounds overflow.
        for model, guard, bad, reason in (
            ("checkoffs", "self.last[i] + 1 >= 0", "self.last[i] + 9223372036854775807 >= 0",
             "a step that involves 1 atom"),
            ("bands", band_guard,
             "all w: Worker { self.level[w] + 9223372036854775807 + 1 <= 1 } || exists w: Worker { self.level[w] == 0 }",
             "a step that involves 1 atom"),
            ("levels", "k + 1", "k - 9223372036854775807 - 1 + 9223372036854775807 + 2",
             "no fixed number of atoms decides a step"),
        ):
            with tempfile.TemporaryDirectory() as temp:
                broken = Path(temp) / "overflow.spock"
                text = stages.with_name(f"{model}.spock").read_text()
                need(text.count(guard) == 1, text)
                broken.write_text(text.replace(guard, bad))
                run = subprocess.run([binary, "check", broken, "--model", model, "--json", "--no-cache"],
                                     capture_output=True, text=True, timeout=60)
                need(run.returncode == 150, (run.stdout, run.stderr))
                error = json.loads(run.stdout)["outcome"]
                need(error["kind"] == "error" and "integer overflow" in error["message"], error)
                refused = prove(broken, model, "Worker", exit_code=15)
                need(refused["scope"] == "every" and not refused["checked"], refused)
                need(reason in refused["result"]["reason"], refused)
        # A write outside the declared range fails even if the authored invariant holds.
        with tempfile.TemporaryDirectory() as temp:
            invalid = Path(temp) / "invalid.spock"
            for model, field, write, bad in (
                ("admissions", "level", "update(i, 2)", "update(i, -1)"),
                ("admissions", "level", "update(i, 2)", "update(i, 3)"),
                ("stamps", "stamps", "{(1, i)}", "{(-1, i)}"),
                ("stamps", "stamps", "{(1, i)}", "{(2, i)}"),
                ("snapshots", "snapshot", "type Level = 0..=1;", "type Level = -2..=1;"),
                ("snapshots", "snapshot", "type Level = 0..=1;", "type Level = 0..=2;"),
            ):
                control = stages.with_name(f"{model}.spock").read_text()
                need(control.count(write) == 1, model)
                invalid.write_text(control.replace(write, bad))
                run = subprocess.run([binary, "check", invalid, "--model", model, "--json", "--no-cache"],
                                     capture_output=True, text=True, timeout=60)
                report = json.loads(run.stdout)
                need(run.returncode == 1 and report["outcome"]["kind"] == "invariant", report)
                need(report["outcome"]["name"].startswith(f"State.{field}: ") and report["trace"], report)
                refused = prove(invalid, model, "Holder", exit_code=15)
                need(refused["scope"] == "every" and not refused["checked"], refused)
                need("no fixed number of atoms decides a step" in refused["result"]["reason"], refused)

        # One worker can sign at the south desk, which belongs to no team.
        # No second worker's signature is needed to break this guard.
        with tempfile.TemporaryDirectory() as temp:
            outside = Path(temp) / "outside.spock"
            control = stages.with_name("teams.spock").read_text()
            outside.write_text(control.replace("{first, second}", "{first}").replace(
                "require d in team && i in self.signed[d];", "require i in self.signed[d];"))
            run = subprocess.run([binary, "check", outside, "--model", "teams", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"] == {"kind": "invariant", "name": "State::on_duty"}
                 and report["trace"], report)
            refused = prove(outside, "teams", "Worker", exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)
            need(refused["varying"][0]["anchor"] == "1", refused)
            need("the invariants are not preserved by a step that involves 1 atom" in refused["result"]["reason"], refused)
        # Each action checks the same readiness predicate on the same state.
        signers = ROOT / "formal/experimental/f0/frontend/v11_family/controls/signers.spock"
        signed = prove(signers, "document", "Signer")
        need(signed["scope"] == "every" and signed["result"]["detail"] == "cutoff-enumeration (bound=2)", signed)
        need(set(signed["checked"]) == {"deadlock freedom", "fault freedom", "State::signed_first"}, signed)
        need(signed["result"]["cpu_seconds"] <= 600 and signed["result"]["peak_mb"] <= 8000, signed)
        with tempfile.TemporaryDirectory() as temp:
            broken = Path(temp) / "partial.spock"
            broken.write_text(signers.read_text().replace(
                "any s: Signer {", "require all t: Signer { !(t in self.signed) };\n        any s: Signer {"))
            check = subprocess.run([binary, "check", broken, "--model", "document", "--json", "--no-cache"],
                                   capture_output=True, text=True, timeout=60)
            witness = json.loads(check.stdout)
            need(check.returncode == 1 and witness["outcome"]["kind"] == "deadlock", witness)
            need(len(witness["trace"][-1]["state"]["signed"]) == 1, witness)
            refused = prove(broken, "document", "Signer", exit_code=15)
            need(not refused["checked"] and "without a step" in refused["result"]["reason"], refused)
        # Opposite votes are different tests. The second copy needs
        # three separate witnesses to a deadlock, Yes, No and Pending.
        poll = stages.with_name("poll.spock").read_text()
        for size, edits in (
            (2, [("!exists m: Member { self.votes[m] == No }", "!exists m: Member { self.votes[m] == Yes }")]),
            (3, [("{east, west}", "{east, west, north}"),
                 ("| Yes | No", "| Yes | No | Withdrawn"),
                 ("== Yes } || exists m: Member { self.votes[m] == No",
                  "!= Yes } || exists m: Member { self.votes[m] == Withdrawn"),
                 ("require all m: Member { self.votes[m] == Yes };", "require all m: Member { self.votes[m] != Pending };"),
                 ("Self { ..self, published: true }", "self")]),
        ):
            with tempfile.TemporaryDirectory() as temp:
                blocked = Path(temp) / "blocked.spock"
                text = poll
                for old, new in edits:
                    need(text.count(old) == 1, old)
                    text = text.replace(old, new)
                blocked.write_text(text)
                run = subprocess.run([binary, "check", blocked, "--model", "poll", "--json", "--no-cache"],
                                     capture_output=True, text=True, timeout=60)
                report = json.loads(run.stdout)
                need(run.returncode == 1 and report["outcome"]["kind"] == "deadlock" and report["trace"], report)
                refused = prove(blocked, "poll", "Member", exit_code=15)
                need(not refused["checked"] and f"without a step, seen on {size} atoms" in refused["result"]["reason"], refused)
        # A complete replay at size three cannot see this action. Closure
        # still has to hold with four distinct desks.
        with tempfile.TemporaryDirectory() as temp:
            broken = Path(temp) / "four.spock"
            extra = """any a: Desk, b: Desk, c: Desk, d: Desk {
                require a != b && a != c && a != d && b != c && b != d && c != d;
                Self { ..self, speaking: self.speaking | {a, b} }
            },"""
            broken.write_text(meeting.read_text().replace("self.begin(),", "self.begin(), " + extra)
                              .replace("{north, east, west}", "{north, east, west, south}"))
            run = subprocess.run([binary, "check", broken, "--model", "council", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"] == {"kind": "invariant", "name": "State::one_speaker"}, report)
            refused = prove(broken, "council", "Desk", exit_code=15)
            need(not refused["checked"] and "pair views do not suffice with 4 atoms" in refused["result"]["reason"], refused)
        with tempfile.TemporaryDirectory() as temp:
            blocked = Path(temp) / "blocked.spock"
            blocked.write_text(reservations.read_text().replace("require !self.held[p].is_empty();", "require false;"))
            run = subprocess.run([binary, "check", blocked, "--model", "seats", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"]["kind"] == "deadlock" and report["trace"], report)
            refused = prove(blocked, "seats", "Person", exit_code=15)
            need(not refused["checked"] and "without a step, seen on 1 atom" in refused["result"]["reason"], refused)
        with tempfile.TemporaryDirectory() as temp:
            blocked = Path(temp) / "blocked.spock"
            choice = "any t in self.opened {"
            blocked.write_text(tickets.read_text().replace(choice, choice + " require false;"))
            run = subprocess.run([binary, "check", blocked, "--model", "tickets", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"]["kind"] == "deadlock" and report["trace"], report)
            refused = prove(blocked, "tickets", "Ticket", exit_code=15)
            need(not refused["checked"] and "without a step, seen on 1 atom" in refused["result"]["reason"], refused)
        with tempfile.TemporaryDirectory() as temp:
            blocked = Path(temp) / "blocked.spock"
            blocked.write_text(gates.read_text().replace("require self.passes.is_empty();",
                                                        "require !self.passes.is_empty();"))
            run = subprocess.run([binary, "check", blocked, "--model", "gates", "--json", "--no-cache"],
                                 capture_output=True, text=True, timeout=60)
            report = json.loads(run.stdout)
            need(run.returncode == 1 and report["outcome"]["kind"] == "deadlock", report)
            need([step["state"]["passes"] for step in report["trace"]] == [[]], report)
            refused = prove(blocked, "gates", "Gate", exit_code=15)
            need(not refused["checked"] and "without a step" in refused["result"]["reason"], refused)

        # Some assignments allow a successor, but the initial one has none.
        request = "State { pending: self.pending | {r}, readers: {}, writers: {} }"
        for model, axis, guard, disabled in (
            ("renewals", "Client", request, "{ require r in self.pending; " + request + " }"),
            ("sessions", "Pilot", "require !self.active;", "require self.active;"),
            ("displays", "Screen", "any m: Message {", "any m: Message { require false;"),
        ):
            with tempfile.TemporaryDirectory() as temp:
                blocked = Path(temp) / "blocked.spock"
                text = stages.with_name(f"{model}.spock").read_text()
                need(text.count(guard) == 1, text)
                blocked.write_text(text.replace(guard, disabled))
                run = subprocess.run([binary, "check", blocked, "--model", model, "--json", "--no-cache"],
                                     capture_output=True, text=True, timeout=60)
                report = json.loads(run.stdout)
                need(run.returncode == 1 and report["outcome"]["kind"] == "deadlock", report)
                refused = prove(blocked, model, axis, exit_code=15)
                need(not refused["checked"] and "without a step" in refused["result"]["reason"], refused)
        if group == "cutoff":
            return

    def check_open_collection(filename: str, model: str, field: str) -> None:
        fixture = Path(__file__).with_name(filename)
        row = prove(fixture, model, "Worker")
        need(row["scope"] == "every" and row["method"] == "symbolic-preservation", row)
        need(set(row["checked"]) == {"fault freedom", "deadlock freedom"}, row)
        with tempfile.TemporaryDirectory() as temp:
            blocked = Path(temp) / "blocked.spock"
            choice = "any w: Worker"
            blocked.write_text(fixture.read_text().replace(choice, f"require self.{field} != {{}};\n        {choice}"))
            run = subprocess.run([binary, "check", blocked, "--model", model, "--json", "--no-cache"],
                                 capture_output=True, text=True)
            need(run.returncode != 0, run.stdout)
            report = json.loads(run.stdout)
            need(report["outcome"]["kind"] == "deadlock", report)
            need([step["state"][field] for step in report["trace"]] == [[]], report)
            refused = prove(blocked, model, "Worker", exit_code=15)
            need(not refused["checked"], refused)

    check_open_collection("open_set_map.spock", "pool", "active")
    check_open_collection("mixed_maps.spock", "jobs", "assigned")

    consensus = SPECS / "consensus.spock"
    votes = prove(consensus, "three_values", "Value")
    need(votes["scope"] == "every" and votes["method"] == "cutoff-enumeration", votes)
    need(votes["varying"][0]["anchor"] == "3" and votes["varying"][0]["domain"] == "1..", votes)
    need(set(votes["checked"]) == {"fault freedom", "State::inv"} and not votes["omissions"], votes)
    result = votes["result"]
    print(result["detail"], result["cpu_seconds"], "CPU s,", result["peak_mb"], "MB", flush=True)
    need(result["detail"] == "cutoff-enumeration (bound=2)", votes)
    need(result["cpu_seconds"] <= 600 and result["peak_mb"] <= 8000, votes)
    live = prove(consensus, "live", "Value", exit_code=15)
    need(live["status"] == "incomplete" and live["checked"] == votes["checked"], live)
    need(live["omissions"] == ["properties@5", "fairness@6"], live)
    need(live["result"]["detail"] == result["detail"], live)

    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "choices.spock"
        # A repeated member and two independent choices. At one atom all three alias.
        pair = consensus.read_text().replace("State { chosen: {v} }",
                                             "any w: Value { State { chosen: {v, w, v} } }")
        source.write_text(pair.replace("self.chosen.len() <= 1", "self.chosen.len() <= 2"))
        allowed = prove(source, "three_values", "Value")
        need(allowed["result"]["detail"] == "cutoff-enumeration (bound=5)", allowed)
        source.write_text(pair)
        run = subprocess.run([binary, "check", source, "--model", "three_values", "--json", "--no-cache"],
                             capture_output=True, text=True, timeout=60)
        report = json.loads(run.stdout)
        need(run.returncode == 1 and report["outcome"]["kind"] == "invariant", report)
        need(report["outcome"]["name"] == "State::inv" and len(report["trace"][-1]["state"]["chosen"]) == 2, report)
        refused = prove(source, "three_values", "Value", exit_code=15)
        need(refused["scope"] == "every" and not refused["checked"], refused)

        source.write_text(consensus.read_text().replace("self.chosen.is_empty()", "self.chosen.len() <= 0"))
        zero = prove(source, "three_values", "Value")
        need(zero["checked"] == votes["checked"] and not zero["omissions"], zero)
        need(zero["result"]["detail"] == result["detail"], zero)
        need(zero["result"]["cpu_seconds"] <= 600 and zero["result"]["peak_mb"] <= 8000, zero)

    def range_violation(source: Path, model: str, field: str, action: str = "State::next") -> dict:
        run = subprocess.run([binary, "check", source, "--model", model, "--json", "--no-cache"],
                             capture_output=True, text=True)
        need(run.returncode != 0, run.stdout)
        report = json.loads(run.stdout)
        need(report["outcome"]["kind"] == "invariant", report)
        need(report["outcome"]["name"].startswith(f"State.{field}: "), report)
        need(report["trace"][-1]["action"] == action, report)
        failed = prove(source, model, "Item", exit_code=15)
        need(not failed["checked"] and "outside the declared control cases" in failed["result"]["reason"], failed)
        return report

    museum_source = EXAMPLES / "museum_capacity.spock"
    visitors = prove(museum_source, "ticketed_entry", "Visitor", exit_code=15)
    need(visitors["status"] == "incomplete" and visitors["checked"] == visitors["requested"], visitors)
    need(visitors["scope"] == "every" and visitors["method"] == "symbolic-preservation", visitors)
    need(visitors["varying"][0]["domain"] == "1.." and visitors["omissions"] == ["symmetry@6"], visitors)
    need(set(visitors["checked"]) == {"fault freedom", "deadlock freedom", "State::fits"}, visitors)
    cache = prove(Path(__file__).with_name("set_bound.spock"), "pair", "Key")
    need(cache["scope"] == "every" and not cache["omissions"], cache)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "changed.spock"
        for old, new, failure in (
            ("len() < CAPACITY", "len() < 3", "invariant"),
            ("self.enter(v), self.leave(v)", "self.enter(v)", "deadlock"),
        ):
            source.write_text(museum_source.read_text().replace(old, new))
            check = subprocess.run([binary, "check", source, "--model", "ticketed_entry", "--json", "--no-cache"],
                                   capture_output=True, text=True, timeout=60)
            actual = json.loads(check.stdout)
            need(check.returncode == 1 and actual["outcome"]["kind"] == failure, actual)
            refused = prove(source, "ticketed_entry", "Visitor", exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)
    if group == "sets":
        return

    # A fixed map still uses its original keys after the type is varied.
    jugs = prove(SPECS / "die_harder.spock", "three_and_five", "Jug", exit_code=15)
    need(jugs["scope"] == "every" and not jugs["checked"], jugs)
    need("renaming Jug atom j1 to " in jugs["result"]["reason"], jugs)

    # The linker, before environment construction, can lose a fixed reference too.
    reach = prove(SPECS / "par_reach.spock", "mc", "Node", exit_code=15)
    need(reach["scope"] == "every" and not reach["checked"], reach)
    need("renaming Node atom n1 to " in reach["result"]["reason"], reach)
    need("at size 4" in reach["result"]["reason"] and "modules: unresolved name n1" in reach["result"]["reason"], reach)

    ledger = EXAMPLES / "stock_ledger.spock"
    commit = SPECS / "tcommit.spock"
    fixed = prove(commit, "three_rms")
    need(fixed["scope"] == "instance" and fixed["fixed"]["RM"] == "3" and not fixed["varying"], fixed)
    all_sizes = prove(commit, "three_rms", "RM")
    need(all_sizes["scope"] == "every" and all_sizes["varying"][0]["anchor"] == "3", all_sizes)
    need(all_sizes["method"] == "symbolic-preservation", all_sizes)
    vouchers = SPECS / "voucher_life_cycle.spock"
    voucher = prove(vouchers, "three_vouchers", "Voucher")
    need(voucher["scope"] == "every" and voucher["method"] == "cutoff-enumeration", voucher)
    need(voucher["varying"][0]["anchor"] == "3" and voucher["varying"][0]["domain"] == "1..", voucher)
    need(set(voucher["checked"]) == {"fault freedom", "State::consistent"} and not voucher["omissions"], voucher)
    need(voucher["result"]["cpu_seconds"] <= 600 and voucher["result"]["peak_mb"] <= 8000, voucher)
    with tempfile.TemporaryDirectory() as temp:
        # Leave the invariant alone and give cancellation the wrong final state.
        source = Path(temp) / "cancel.spock"
        source.write_text(vouchers.read_text().replace("update(v, Cancelled)", "update(v, Phantom)"))
        check = subprocess.run([binary, "check", source, "--model", "three_vouchers", "--json", "--no-cache"],
                               capture_output=True, text=True)
        witness = json.loads(check.stdout)
        need(check.returncode == 1 and witness["outcome"] == {"kind": "invariant", "name": "State::consistent"}, witness)
        failed = prove(source, "three_vouchers", "Voucher", exit_code=15)
        need(not failed["checked"] and "not preserved by a step" in failed["result"]["reason"], failed)
    for name in ("asynch_interface", "channel"):
        wire = prove(SPECS / f"{name}.spock", "three_data", "Data")
        need(wire["scope"] == "every" and wire["method"] == "symbolic-preservation", wire)
        need(wire["varying"][0]["domain"] == "1.." and not wire["omissions"], wire)
        need(set(wire["checked"]) == {"fault freedom", "deadlock freedom"}, wire)
    pair = Path(__file__).with_name("ranged_pair.spock")
    swapped = prove(pair, "pair", "Item")
    need(swapped["scope"] == "every" and swapped["method"] == "symbolic-preservation", swapped)
    need(set(swapped["checked"]) == {"fault freedom", "deadlock freedom"}, swapped)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "pair.spock"
        # A tuple can carry an independent payload and a control together.
        source.write_text(pair.read_text().replace("type Item;", "type Item;\ntype Phase = 2..=3;")
                          .replace("phase: 2..=3,", "phase: Phase, slot: (Item, Phase),")
                          .replace("phase: 2 }", "phase: 2, slot: (right, 3) }")
                          .replace("phase: 5", "slot: (self.left, self.phase), phase: 5"))
        prove(source, "pair", "Item")

        # The first transition leaves the range. Spock gives a concrete witness
        # at the anchor, while symbolic preservation must refuse the family.
        source.write_text(pair.read_text().replace("5 - self.phase", "6 - self.phase"))
        report = range_violation(source, "pair", "phase")
        need(report["outcome"] == {"kind": "invariant", "name": "State.phase: 2..=3"}, report)
        need([step["state"]["phase"] for step in report["trace"]] == [2, 4], report)

    seats = prove(EXAMPLES / "seat_reservations.spock", "first_booking_wins", "Guest", exit_code=15)
    need(seats["checked"] == ["fault freedom"], seats)
    need(any(s.startswith("step_properties@") for s in seats["omissions"]), seats)
    queue = Path(__file__).with_name("fixed_set_map.spock")
    sent = prove(queue, "queue", "Payload")
    need(sent["scope"] == "every" and sent["method"] == "symbolic-preservation", sent)
    need(set(sent["checked"]) == {"fault freedom", "deadlock freedom"}, sent)
    with tempfile.TemporaryDirectory() as temp:
        blocked = Path(temp) / "blocked.spock"
        blocked.write_text(queue.read_text().replace("any { self.send(k, x), self.clear(k) }", "self.send(k, x)"))
        run = subprocess.run([binary, "check", blocked, "--model", "queue", "--json", "--no-cache"],
                             capture_output=True, text=True)
        need(run.returncode != 0, run.stdout)
        report = json.loads(run.stdout)
        need(report["outcome"]["kind"] == "deadlock", report)
        need(len(report["trace"][-1]["state"]["pending"]) == 2, report)
        failed = prove(blocked, "queue", "Payload", exit_code=15)
        need(not failed["checked"] and "may deadlock" in failed["result"]["reason"], failed)
    guarded = Path(__file__).with_name("guarded_range.spock")
    flags = prove(guarded, "guarded", "Item")
    need(flags["scope"] == "every" and flags["method"] == "symbolic-preservation", flags)
    need(set(flags["checked"]) == {"fault freedom", "deadlock freedom"}, flags)
    with tempfile.TemporaryDirectory() as temp:
        # The bad write requires both the Busy phase and the changed map entry.
        source = Path(temp) / "guarded.spock"
        source.write_text(guarded.read_text().replace("true), slot: 1", "true), slot: 3"))
        report = range_violation(source, "guarded", "slot", "State::finish")
        need([step["state"]["slot"] for step in report["trace"]] == [1, 2, 3], report)
    tagged = Path(__file__).with_name("tagged_slots.spock")
    filled = prove(tagged, "tagged", "Item")
    need(filled["scope"] == "every" and filled["method"] == "symbolic-preservation", filled)
    need(set(filled["checked"]) == {"fault freedom", "deadlock freedom"}, filled)
    with tempfile.TemporaryDirectory() as temp:
        # Only the Some branch writes outside the key range. The slot field stays valid.
        source = Path(temp) / "tagged.spock"
        source.write_text(tagged.read_text().replace("update(slot,", "update(if slot == 2 { 3 } else { slot },"))
        report = range_violation(source, "tagged", "slots")
        need([step["state"]["slot"] for step in report["trace"]] == [1, 1, 2], report)
        need([key for key, _ in report["trace"][-1]["state"]["slots"]] == [1, 2, 3], report)
    containers = Path(__file__).with_name("ranged_containers.spock")
    nested = prove(containers, "containers", "Item")
    need(nested["scope"] == "every" and nested["method"] == "symbolic-preservation", nested)
    need(set(nested["checked"]) == {"fault freedom", "deadlock freedom"}, nested)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "containers.spock"
        for old, new, field in (
            ("update(1,", "update(3,", "slots"),
            ("Some(3)", "Some(4)", "slots"),
            ("{2, 3}", "{1, 3}", "seen"),
            ("[3, 2, 3]", "[3, 2, 4]", "history"),
        ):
            source.write_text(containers.read_text().replace(old, new))
            range_violation(source, "containers", field)
    choices = Path(__file__).with_name("map_choices.spock")
    small = subprocess.run([binary, "check", choices, "--model", "choices", "--json", "--no-cache"],
                           capture_output=True, text=True, check=True)
    need(json.loads(small.stdout)["distinct"] == 4, small.stdout)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "maps.spock"
        keys = ", ".join(f"k{i}" for i in range(55))
        source.write_text(choices.read_text().replace("{a, b}", "{" + keys + "}"))
        large = subprocess.run([binary, "check", source, "--model", "choices", "--json", "--no-cache"],
                               capture_output=True, text=True)
        report = json.loads(large.stdout)
        need(large.returncode == 150 and report["outcome"]["cause"] == "limit", report)
        need("more such maps" in report["outcome"]["message"] and not report["trace"], report)

        blocked = prove(choices, "choices", "Key", exit_code=15)
        need(blocked["status"] == "incomplete" and not blocked["checked"], blocked)
        need("set budget at 55 atoms of Key" in blocked["result"]["reason"], blocked)

        # One value per key gives one map at every size. An unresolved
        # symbolic choice alone cannot establish a reader limit.
        source.write_text(choices.read_text().replace("{0, 1}", "{0}"))
        single = prove(source, "choices", "Key", exit_code=15)
        need("cannot split" in single["result"]["reason"] and "set budget" not in single["result"]["reason"], single)

    seats = prove(EXAMPLES / "seat_reservations.spock", "first_booking_wins", "Seat", exit_code=15)
    need(seats["scope"] == "every" and seats["method"] == "symbolic-preservation", seats)
    need(seats["requested"] == ["fault freedom", "State::bookings_kept"], seats)
    need(seats["status"] == "incomplete" and seats["checked"] == ["fault freedom"], seats)
    need(seats["omissions"] == ["step_properties@5"], seats)
    flags = Path(__file__).with_name("open_keys.spock")
    keys = prove(flags, "pair", "Key")
    need(keys["scope"] == "every" and keys["method"] == "symbolic-preservation", keys)
    need(set(keys["checked"]) == {"fault freedom", "deadlock freedom"}, keys)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "flags.spock"
        for old, new, failure in (
            ("contains_key(k) {", "contains_key(k) { require false;", "deadlock"),
            ("update(k, true)", "update(k, self.flags[k])", "error"),
        ):
            source.write_text(flags.read_text().replace(old, new))
            check = subprocess.run([binary, "check", source, "--model", "pair", "--json", "--no-cache"],
                                   capture_output=True, text=True, timeout=60)
            outcome = json.loads(check.stdout)["outcome"]
            need(check.returncode != 0 and outcome["kind"] == failure, outcome)
            if failure == "error":
                need("key" in outcome["message"] and "map" in outcome["message"], outcome)
            refused = prove(source, "pair", "Key", exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)
    bounded = prove(SPECS / "barrier.spock", "six", "N=1..16777216")
    need(bounded["scope"] == "range" and bounded["varying"][0]["domain"] == "1..=16777216", bounded)
    need(bounded["varying"][0]["anchor"] == "6", bounded)
    prove(SPECS / "barrier.spock", "six", "N", exit_code=15)
    stock = prove(ledger, "conserved", "STOCK")
    need(stock["scope"] == "range" and stock["fixed"]["RETURN_UNIT"] == "true", stock)
    need(not stock["omissions"] and "State::nonnegative" in stock["checked"], stock)
    lost = prove(ledger, "lost_unit", "STOCK=1..9223372036854775807", exit_code=1)
    need(bool(lost["result"]["witness"]["trace"]) and lost["fixed"]["RETURN_UNIT"] == "false", lost)
    partial = prove(SPECS / "coffee_can.spock", "hundred_beans", "MAX_BEAN_COUNT=1..4611686018427387903", exit_code=15)
    need(partial["varying"][0]["anchor"] == "100", partial)
    need({item.split("@")[0] for item in partial["omissions"]} >= {"properties", "fairness"}, partial)
    need({"State::monotonic_decrease", "State::loop_invariant"} <= set(partial["checked"]), partial)
    need("State::eventually_terminates" not in partial["checked"], partial)
    # At 2^62, two independently legal choices can overflow before init can reject their sum.
    overflow = prove(SPECS / "coffee_can.spock", "hundred_beans", "MAX_BEAN_COUNT=1..4611686018427387904", exit_code=15)
    need(not overflow["checked"] and "a guard faults in the start obligation" in overflow["result"]["reason"], overflow)

    # A candidate at one value cannot refute a mixed domain. On the last two values 2 + RHO always overflows.
    clock = SPECS / "real_time_hour_clock.spock"
    mixed = prove(clock, "mc", "RHO", exit_code=15)
    need(not mixed["checked"] and "witness" not in mixed["result"], mixed)
    need("a guard faults in the step obligation" in mixed["result"]["reason"], mixed)
    need("candidate step fault at RHO = 9223372036854775807" in mixed["result"]["reason"], mixed)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / clock.name
        for rho in (9223372036854775806, 9223372036854775807):
            source.write_text(clock.read_text().replace("const RHO = 1;", f"const RHO = {rho};"))
            run = subprocess.run([binary, "check", source, "--model", "mc", "--json", "--no-cache"],
                                 capture_output=True, text=True)
            need(run.returncode == 150, (rho, run.stdout, run.stderr))
            error = json.loads(run.stdout)["outcome"]
            need(error["kind"] == "error" and "integer overflow" in error["message"], error)
            need("SECONDS_PER_HOUR + RHO" in source.read_text().splitlines()[error["location"]["line"] - 1], error)

    for name, fixed_name in (("DNA", "PRIMER"), ("PRIMER", "DNA")):
        single = prove(SPECS / "pcr_clean.spock", "five", name + "=1..2147483647")
        need(single["fixed"][fixed_name] == "5", single)
    prove(SPECS / "pcr_clean.spock", "five", "DNA=1..2147483647", "PRIMER=1..2147483647", exit_code=15)
    natural = prove(EXAMPLES / "natural_stock.spock", "two_units", "STOCK")
    need(natural["varying"][0]["domain"] == "0..=9223372036854775807", natural)
    museum = prove(EXAMPLES / "museum_capacity.spock", "ticketed_entry", "CAPACITY=1..9223372036854775807", exit_code=15)
    need(any(s.startswith("symmetry@") for s in museum["omissions"]), museum)
    inherited = prove(SPECS / "ddmin.spock", "ddmin_protocol_singleton", "BUDGET=96..9223372036854775807", exit_code=15)
    need(any(s.startswith("step_properties@") for s in inherited["omissions"]), inherited)
    need("State::step_monotone" not in inherited["checked"], inherited)
    need(inherited["fixed"]["ORACLE_KIND"] == "0", inherited)
    tickets = Path(__file__).with_name("variant_payload.spock")
    carried = prove(tickets, "two", "User")
    need(carried["scope"] == "every" and carried["method"] == "symbolic-preservation", carried)
    need(set(carried["checked"]) == {"fault freedom", "deadlock freedom", "State::valid"}, carried)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "tickets.spock"
        # Held(a) and Held(b) have the same tag but different payloads when a != b.
        for old, new, failure in (
            ("{ self.ready }", "{ all a: User, b: User { self.tickets[a] != Held(a) || self.tickets[a] == Held(b) } }", "invariant"),
            ("paid: true", "paid: 1 / (if self.ready { 0 } else { 1 }) == 0", "error"),
        ):
            source.write_text(tickets.read_text().replace(old, new))
            check = subprocess.run([binary, "check", source, "--model", "two", "--json", "--no-cache"],
                                   capture_output=True, text=True, timeout=60)
            outcome = json.loads(check.stdout)["outcome"]
            need(check.returncode != 0 and outcome["kind"] == failure, outcome)
            if failure == "error":
                need("division by zero" in outcome["message"], outcome)
            failed = prove(source, "two", "User", exit_code=15)
            need(failed["scope"] == "every" and not failed["checked"], failed)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "other.spock"
        optional = ROOT / "formal/experimental/f0/frontend/v11_family/controls/optional.spock"
        replies = prove(optional, "pair", "Client")
        need(replies["scope"] == "every" and "State::valid" in replies["checked"], replies)
        source.write_text(optional.read_text().replace("Some(true)", "Some(false)"))
        check = subprocess.run([binary, "check", source, "--model", "pair", "--json", "--no-cache"],
                               capture_output=True, text=True)
        witness = json.loads(check.stdout)
        need(witness["outcome"] == {"kind": "invariant", "name": "State::valid"}, witness)
        need(len(witness["trace"]) == 2, witness)
        failed = prove(source, "pair", "Client", exit_code=15)
        need(failed["scope"] == "every" and not failed["checked"], failed)
        need("not preserved by a step" in failed["result"]["reason"], failed)

        # A source atom may happen to have the same spelling as a reader marker.
        plain = (Path(__file__).resolve().parents[1] / "v11_family/controls/plain.spock").read_text()
        source.write_text(plain.replace("type RM;", "type RM;\nconst LEADER: RM;")
                          .replace("rm -> false", "rm -> rm == LEADER")
                          .replace("{r1, r2, r3};", "{atom0, r2, r3};\n    const LEADER = atom0;"))
        dependent = prove(source, "three", "RM", exit_code=15)
        need(dependent["fixed"]["LEADER"] == "atom0" and not dependent["checked"], dependent)
        need("renaming RM atom atom0 to " in dependent["result"]["reason"], dependent)

        # Both slots may be populated independently. Requiring an empty
        # slot before writing leaves a full map with no successor.
        slots = """type Slot;
type Payload;
struct Box { entries: Map<Slot, Payload> }
impl Box {
    action init() -> Box { Box { entries: {} } }
    action next(self) -> Box {
        any k: Slot, x: Payload {
            Self { entries: self.entries.update(k, x) }
        }
    }
}
model writes {
    type Slot = {left_slot, right_slot};
    type Payload = {red, blue};
    init = Box::init;
    next = Box::next;
    deadlock = true;
}
"""
        source.write_text(slots)
        writes = prove(source, "writes", "Payload")
        need(writes["method"] == "symbolic-preservation" and writes["scope"] == "every", writes)
        need(set(writes["checked"]) == {"fault freedom", "deadlock freedom"}, writes)
        source.write_text(slots.replace("Self {", "require !self.entries.contains_key(k); Self {"))
        ordinary = subprocess.run([binary, "check", source, "--model", "writes", "--json"],
                                  capture_output=True, text=True)
        need(ordinary.returncode != 0, (ordinary.stdout, ordinary.stderr))
        report = json.loads(ordinary.stdout)
        need(report["outcome"]["kind"] == "deadlock", report)
        need(len(report["trace"][-1]["state"]["entries"]) == 2, report)
        full = prove(source, "writes", "Payload", exit_code=15)
        need(not full["checked"] and "may deadlock" in full["result"]["reason"], full)
        # A literal map can be folded into the enclosing record. An
        # update outside those slots must still discharge closure.
        numbered = """type Payload;
struct Box { entries: Map<Int, Option<Payload>> }
impl Box {
    action init() -> Box { Box { entries: {1 -> None, 2 -> None} } }
    action next(self) -> Box {
        any x: Payload {
            Self { entries: self.entries.update(2, Some(x)) }
        }
    }
}
model writes {
    type Payload = {red, blue};
    init = Box::init;
    next = Box::next;
    deadlock = true;
}
"""
        source.write_text(numbered)
        need(prove(source, "writes", "Payload")["scope"] == "every")
        source.write_text(numbered.replace("update(2", "update(3"))
        extra = prove(source, "writes", "Payload", exit_code=15)
        need(not extra["checked"] and "outside the declared control cases" in extra["result"]["reason"], extra)
        handshake = (SPECS / "asynch_interface.spock").read_text()
        for old, new, reason in (
            ("1 - self.rdy", "2 - self.rdy", "outside the declared control cases"),
            ("self.rdy != self.ack", "self.rdy == self.ack", "may deadlock"),
        ):
            source.write_text(handshake.replace(old, new))
            failed = prove(source, "three_data", "Data", exit_code=15)
            need(failed["scope"] == "every" and not failed["checked"], failed)
            need(reason in failed["result"]["reason"], failed)
        source.write_text(commit.read_text().replace("type RM = {r1, r2, r3};", "").replace("RM", "Party"))
        unset = prove(source, "three_rms")
        need(unset["scope"] == "every" and unset["varying"][0]["name"] == "Party", unset)
        need("anchor" not in unset["varying"][0], unset)
        source.write_text(source.read_text().replace(" && self.can_commit()", ""))
        prove(source, "three_rms", exit_code=15)
        # Violated `inductive` predicates are checked invariants and must never be
        # dropped as harmless omissions in partial-map, bounded, or cutoff proofs.
        for stem, text, model, axis in (
            ("flags_ind.spock", flags.read_text(), "pair", "Key"),
            ("pair_ind.spock", pair.read_text(), "pair", "Item"),
            ("plain_ind.spock", plain, "three", "RM"),
        ):
            source = Path(temp) / stem
            source.write_text(
                text.replace("action next(self) -> State {",
                             "fn bad(self) -> Bool { false }\n    action next(self) -> State {")
                .replace("next = State::next;", "next = State::next;\n    inductive = [State::bad];")
            )
            check = subprocess.run([binary, "check", source, "--model", model, "--json", "--no-cache"],
                                   capture_output=True, text=True, timeout=60)
            outcome = json.loads(check.stdout)["outcome"]
            need(check.returncode != 0 and outcome == {"kind": "invariant", "name": "State::bad"}, outcome)
            refused = prove(source, model, axis, exit_code=15)
            need(refused["scope"] == "every" and not refused["checked"], refused)

        # A valid `inductive` predicate is expanded into the kernel-checked invariants.
        source = Path(temp) / "pair_ind_ok.spock"
        source.write_text(
            pair.read_text()
            .replace("action next(self) -> State {",
                     "fn valid(self) -> Bool { self.phase >= 2 && self.phase <= 3 }\n    action next(self) -> State {")
            .replace("next = State::next;", "next = State::next;\n    inductive = [State::valid];")
        )
        valid_ind = prove(source, "pair", "Item")
        need(valid_ind["scope"] == "every" and not valid_ind["omissions"], valid_ind)
        need("State::valid" in valid_ind["checked"], valid_ind)

        # A refined spec whose `next` faults in any branch must fail on both kernel and SMT.
        refine_fault = """struct Abs { x: Int }
impl Abs {
    action init() -> Abs { Abs { x: 0 } }
    action next(self) -> Abs { any { self, Abs { x: 1 / 0 } } }
}
spec high {
    init = Abs::init;
    next = Abs::next;
}
const N: Nat;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 }
    fn as_abs(self) -> Abs { Abs { x: self.x } }
}
model m {
    const N = 2;
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    refines = [high via State::as_abs];
    deadlock = false;
}
"""
        source = Path(temp) / "refine_fault.spock"
        source.write_text(refine_fault)
        check = subprocess.run([binary, "check", source, "--model", "m", "--json", "--no-cache"],
                               capture_output=True, text=True, timeout=60)
        need(check.returncode == 150, (check.returncode, check.stdout, check.stderr))
        prove(source, "m", exit_code=15)
        if shutil.which("z3"):
            smt_fixed = prove(source, "m", exit_code=15, backend="smt")
            need(smt_fixed["result"]["failed"] > 0, smt_fixed)
            smt_vary = prove(source, "m", "N", exit_code=15, backend="smt")
            need(smt_vary["result"]["failed"] > 0, smt_vary)

        source = Path(temp) / "other.spock"
        source.write_text(ledger.read_text().replace("const STOCK = 2;", "").replace("STOCK", "AMOUNT"))
        unset_number = prove(source, "conserved")
        need(unset_number["varying"][0]["domain"] == "0..=9223372036854775807", unset_number)
        need("anchor" not in unset_number["varying"][0], unset_number)
        need(not unset_number["omissions"] and "State::nonnegative" in unset_number["checked"], unset_number)

        # Setting a local flag without its shared flag breaks the tuple invariant.
        flags = Path(__file__).resolve().parents[1] / "v11_family/controls/tuple.spock"
        need(prove(flags, "pair", "Node")["scope"] == "every")
        source.write_text(flags.read_text().replace("true), true", "true), false"))
        check = subprocess.run([binary, "check", source, "--model", "pair", "--no-cache", "--json"],
                               capture_output=True, timeout=60)
        report = json.loads(check.stdout)
        need(report["outcome"]["kind"] == "invariant" and report["trace"], report)
        broken = prove(source, "pair", "Node", exit_code=15)
        need(broken["scope"] == "every" and not broken["checked"], broken)
        need("consistent does not hold after a step" in broken["result"]["reason"], broken)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), sys.argv[2] if len(sys.argv) > 2 else "")
