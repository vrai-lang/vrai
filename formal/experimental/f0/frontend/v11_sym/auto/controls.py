"""Controls of the automatic proposer: what must not decide a proposal, and what must not pass as a proof.

    python3 -B controls.py BUILD OUT LEAN DUMP NATIVE [NAME ...]

The models are those of `development/`, which were written for this lane. `partial` and `dealt` also exercise corpus models.
"""
import csv
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from dataclasses import replace
from pathlib import Path
from typing import Any, Callable
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import propose  # noqa: E402
from propose import Auto, Proposal, Request, attempt, final, graph_of  # noqa: E402

MODELS = HERE / "development"
GENERAL = runpy.run_path(str(propose.SYM / "general.py"))
# What each model of `development/` has to come to: the outcome, and what the claim leaves out.
WANT = {"stock::deliveries": ("safe", "full"),
        "lease::six": ("safe", "full"), "purses::four": ("safe", "full"), "belt::three": ("safe", "full"),
        "bulletin::three": ("safe", "full"), "kiln::tall": ("safe", "full"), "semaphore::eight": ("safe", "full"),
        "courier::four": ("safe", "full"), "committee::six": ("safe", "full"), "replica::five": ("safe", "full"),
        "replica::told": ("safe", "full"),
        "tanks::ninety": ("safe", "full"), "tanks::leaky": ("violation", "-"), "lease::careless": ("violation", "-"),
        "roster::independent": ("safe", "full"), "roster::conflict": ("violation", "-"),
        "runners::three": ("safe", "full"), "brewery::small": ("safe", "full"), "odometer::capped": ("safe", "full"),
        "odometer::endless": ("open", "-"), "odometer::nearly": ("violation", "-"),
        "gauge::five": ("safe", "full"), "sensor::calibrate": ("safe", "full"),
        "porters::three": ("safe", "full"), "parcel::three": ("safe", "full"),
        "library::two": ("safe", "full"), "library::twice": ("violation", "-"),
        "jury::six": ("safe", "full"), "jury::lots": ("safe", "full"), "supper::six": ("safe", "full"),
        "badges::staffed": ("safe", "full"), "badges::closing": ("safe", "full"), "badges::revoked": ("violation", "-"),
        "launch::five": ("safe", "full"), "launch::hasty": ("violation", "-"),
        "pigments::press": ("safe", "full"), "inspection::readings": ("safe", "full"), "docks::shifts": ("safe", "full"),
        "clinic::four": ("safe", "full"), "clinic::early": ("violation", "-"),
        "dispatch::checked": ("safe", "full"), "dispatch::missing": ("violation", "-"),
        "relay::five": ("safe", "full"), "relay::lit": ("violation", "-")}
# A sample that is far too small to have every state.
SMALL = replace(propose.POLICY, states=40, broad=15, walks=4)
COUNT = 0


def need(ok: bool, what: str) -> None:
    global COUNT
    if not ok:
        raise SystemExit(f"FAILED {what}")
    COUNT += 1
    print(f"passed\t{what}", flush=True)


def source(name: str) -> str:
    return (MODELS / f"{name}.spock").read_text()


class Bench:
    def __init__(self, paths: dict[str, Path]) -> None:
        self.paths = paths

    def request(self, at: str, files: dict[str, str], model: str) -> Request:
        """A request for the first of these files, in a directory of its own."""
        place = self.paths["out"] / "sources" / at
        place.mkdir(parents=True)
        for name, text in files.items():
            (place / f"{name}.spock").write_text(text)
        return Request(graph_of(self.paths["dump"], place / f"{next(iter(files))}.spock"), model)

    def proposed(self, at: str, request: Request) -> dict[str, Any]:
        """The strategy for a request, without its proof."""
        receipt = attempt(request, self.paths, at, prove_it=False)
        need(receipt["outcome"] == "proposed", f"{at}: a proposal is made ({receipt['kind']}, {receipt['detail']})")
        return json.loads((self.paths["out"] / at / "strategy.json").read_text())


def settles(b: Bench) -> None:
    """Every development model, from its source to the audit of its proof or to a run that the kernel replays."""
    receipts = []
    for name, (outcome, scope) in WANT.items():
        file, model = name.split("::")
        receipts.append(attempt(Request(graph_of(b.paths["dump"], MODELS / f"{file}.spock"), model), b.paths, name.replace("::", "_")))
        propose.table(b.paths["out"] / "results.tsv", receipts)
        r = receipts[-1]
        need((r["outcome"], r.get("scope", "-")) == (outcome, scope),
             f"{name}: {r['outcome']} {r.get('scope', '-')} {r.get('covers', '-')} {r['kind']} {r['detail']}")


def guarded(b: Bench) -> None:
    """Every pair occurs, but the three switches together would trip the circuit."""
    text = source("interlock")
    for at, model, outcome in (("limited", text, "safe"), ("bypassed", text.replace("require !(a && b && c);", ""), "violation")):
        r = attempt(b.request(at, {"interlock": model}, "checked"), b.paths, at)
        need(r["outcome"] == outcome and (outcome != "safe" or r["scope"] == "full"),
             f"interlock::{at}: {r['outcome']} {r['kind']} {r['detail']}")
    plan = json.loads((b.paths["out"] / "limited/strategy.json").read_text())
    need(any(k == "guarded" for k, _ in plan["invariants"]), f"a guarded exclusion proves safety: {plan['invariants']}")


def resume(b: Bench) -> None:
    """End the first split after it finds a strengthening. The next must check it without learning it again."""
    text = source("interlock").replace("struct State {", "type Setting = 1..=2;\nstruct State { setting: Setting,")
    text = text.replace("State { left:", "State { setting: 1, left:")
    request = b.request("resume", {"interlock": text}, "checked")
    turn = Auto.turn

    def interrupted(a: Auto) -> None:
        turn(a)
        if a.way == 0 and a.awake():
            raise propose.Open("budget", "simulated end of first split")

    with mock.patch.object(Auto, "turn", interrupted):
        r = attempt(request, b.paths, "resume")
    need(r["outcome"] == "safe" and r["scope"] == "full", f"resumed proof: {r['outcome']} {r['detail']}")
    log = b.paths["out"] / "resume/request_checked/log.jsonl"
    events = [json.loads(line) for line in log.read_text().splitlines()]
    need(any(e["event"] == "open" and e["kind"] == "budget" for e in events)
         and sum(e["event"] == "used" for e in events) == 1, "the second split rechecks the first exclusion without rediscovering it")


def records(b: Bench) -> None:
    """A red visitor badge is never issued. Either field alone occurs on a real badge."""
    text = source("passes")
    broken = text.replace("color: Red, visitor: false", "color: Red, visitor: true")
    for name, model, outcome in (("issued", text, "safe"), ("visitor", broken, "violation")):
        r = attempt(b.request(name, {"passes": model}, "checked"), b.paths, name)
        need(r["outcome"] == outcome and (outcome != "safe" or r["scope"] == "full"),
             f"passes::{name}: {r['outcome']} {r['kind']} {r['detail']}")


def removals(b: Bench) -> None:
    """Removing a symbolic key needs no list of its values. Omitting the removal still fails."""
    for model, outcome in (("delivered", "safe"), ("stale", "violation")):
        request = b.request(model, {"ports": source("ports")}, model)
        r = attempt(request, b.paths, model)
        need(r["outcome"] == outcome and (outcome != "safe" or r["scope"] == "full"),
             f"ports::{model}: {r['outcome']} {r['kind']} {r['detail']}")
    numbers = json.loads((b.paths["out"] / "delivered/strategy.json").read_text())["numbers"]
    need([n["listed"] for n in numbers] == [False], f"the port stays symbolic: {numbers}")


def buffers(b: Bench) -> None:
    """Replay the two sequence laws and check that a stale counter still fails."""
    for file, model, outcome in (("batch", "recorded", "safe"), ("batch", "forgotten", "violation"), ("tray", "packed", "safe")):
        request = b.request(model, {file: source(file)}, model)
        r = attempt(request, b.paths, model)
        need(r["outcome"] == outcome and (outcome != "safe" or r["scope"] == "full"),
             f"{file}::{model}: {r['outcome']} {r['kind']} {r['detail']}")


def renamed(text: str, names: dict[str, str]) -> str:
    return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: names.get(m[0], m[0]), text)


NAMES = {"Client": "Zebra", "Stage": "Apex", "Resting": "Zz", "Asking": "Yy", "Holding": "Bb", "Finished": "Aa", "stage": "zone",
         "lease": "about", "exclusive": "unshared", "six": "alpha", "ask": "t9", "grant": "t8", "release": "t1", "again": "t0"}


def invariance(b: Bench) -> None:
    """Names, places and layout decide nothing."""
    text = source("lease")
    first = b.proposed("as_written", b.request("as_written", {"lease": text}, "six"))
    laid = re.sub(r"\n\s*", "\n\n   ", re.sub(r"//.*", "", text))
    for what, request in (
            ("another place and file name", b.request("moved/far/away", {"ewd998": text}, "six")),
            ("another layout, without comments", b.request("laid_out", {"lease": laid}, "six")),
            ("other names", b.request("renamed", {"lease": renamed(text, NAMES)}, NAMES["six"]))):
        need(b.proposed(what.replace(" ", "_").replace(",", ""), request) == first, f"{what}: the same strategy")

    paint = source("pigments")
    names = {"press": "loom", "Ink": "Thread", "Cyan": "Silk", "Gold": "Wool", "blue": "soft", "yellow": "warm"}
    ink = b.proposed("paint", b.request("paint", {"ink": paint}, "press"))
    cloth = b.proposed("cloth", b.request("cloth", {"fabric": renamed(paint, names)}, "loom"))
    need(ink == cloth and any(k == "law" and text.startswith("phases ") for k, text in ink["invariants"]),
         "two exclusive counts give the same phase law after renaming")

    strip = source("inspection")
    alt = renamed(strip, {"first": "a", "last": "z", "readings": "probe", "strip": "band"})
    scan = b.proposed("scan", b.request("scan", {"strip": strip}, "readings"))
    other = b.proposed("other", b.request("other", {"band": alt}, "probe"))
    need(scan == other and any(k == "law" and text.startswith("window ") for k, text in scan["invariants"]),
         "a zero-based interval gives the same midpoint laws after renaming")

    yard = source("docks")
    alt = renamed(yard, {"Yard": "Depot", "shifts": "dispatch", "loads": "bins", "limit": "capacity",
                          "front": "left", "back": "right", "alarm": "stop", "closed": "finished"})
    dock = b.proposed("dock", b.request("dock", {"docks": yard}, "shifts"))
    depot = b.proposed("depot", b.request("depot", {"depot": alt}, "dispatch"))
    need(dock == depot and any(k == "law" and text.startswith("window ") for k, text in dock["invariants"]),
         "an unsorted queue gives the same region comparisons after renaming")


def inductive(b: Bench) -> None:
    """A sufficient inductive predicate can prove the assertion without assuming the assertion at each step."""
    text = source("tanks").replace("impl State {", """impl State {
    fn space(self) -> Bool { self.left < CAP || self.right == 0 }
    fn fits(self) -> Bool { self.left + self.right <= CAP }
    fn empty(self) -> Bool { self.left == 0 && self.right == 0 }""")
    text = text.replace("model ninety {", """model ninety {
    invariants = [State::space];
    inductive = [State::fits];""")
    r = attempt(b.request("fits", {"tanks": text}, "ninety"), b.paths, "fits")
    need(r["outcome"] == "safe" and "inductive" in r["scope"] and r["origins"] == "predicate of the source 1",
         f"the total alone proves space: {r['outcome']}, {r.get('scope')}, {r.get('origins')}, {r['detail'][:80]}")
    alt = renamed(text, {"fits": "holds", "space": "available", "ninety": "large"})
    other = b.proposed("within", b.request("within", {"water": alt}, "large"))
    need(other == json.loads((b.paths["out"] / "fits" / "strategy.json").read_text()),
         "the induction argument is the same after renaming its predicate")
    wrong = text.replace("inductive = [State::fits]", "inductive = [State::empty]")
    r = attempt(b.request("false_induction", {"tanks": wrong}, "ninety"), b.paths, "false_induction")
    need(r["outcome"] == "safe" and "inductive" in r["scope"] and "declared" in r["origins"],
         f"a false inductive predicate leaves the ordinary proof available: {r['outcome']}, {r.get('origins')}")
    filtered = text.replace("impl State {", """impl State {
    fn shrinks(self, next: State) -> Bool { next.left + next.right <= self.left + self.right }""")
    filtered = filtered.replace("model ninety {", """model ninety {
    constraints = [State::space];
    step_constraints = [State::shrinks];""")
    b.proposed("filtered", b.request("filtered", {"water": filtered}, "ninety"))
    request = json.loads((b.paths["out"] / "filtered" / "request_ninety" / "request.json").read_text())
    need(request["limits"] == ["State::space"], f"only state constraints can be induction predicates: {request['limits']}")


def forwarded(b: Bench) -> None:
    """The lease proof needs the stage of each client, even when a second module declares the stages."""
    local = source("lease")
    stage = next(line for line in local.splitlines() if line.startswith("type Stage ="))
    files = {"desk": local.replace(stage, "use protocol as api;\ntype Stage = api::Stage;"),
             "protocol": "use states as detail;\ntype Stage = detail::Stage;", "states": stage}
    r = attempt(b.request("through_aliases", files, "six"), b.paths, "forwarded")
    need((r["outcome"], r.get("scope")) == ("safe", "full"),
         f"lease through two module aliases: {r['outcome']} {r['kind']} {r['detail']}")


def keyed(b: Bench) -> None:
    """A policy that knows a name is caught by the control above."""
    honest = propose.splits

    def cheat(auto: list[str]) -> Any:
        return lambda common, parts: [{**x, "guards": 7} if "six" in auto else x for x in honest(common, parts)]

    def strategy(at: str, model: str, text: str) -> dict[str, Any]:
        with mock.patch.object(propose, "splits", cheat([model])):
            return b.proposed(at, b.request(at, {"lease": text}, model))

    text = source("lease")
    need(strategy("keyed", "six", text) != strategy("keyed_renamed", NAMES["six"], renamed(text, NAMES)),
         "a shortcut for one name shows as another strategy")


def gauge_proofs(b: Bench) -> dict[str, Any]:
    """Check the final numeric domains and splits, after the proposer has tried to remove listings."""
    text = source("gauge")
    request = b.request("gauge", {"gauge": text}, "five")
    honest = propose.splits
    failure = ["step", "no-witness"]

    def splits(term: Any) -> list[list[Any]]:
        # Cert.move and Case.move with Move.split. Cell 3 is the slip, not a number.
        match term:
            case [0 | 1, [0, int(i)], list() as kids] if i < 3 and len(kids) > 1:
                return [term] + splits(kids)
            case list():
                return [move for child in term for move in splits(child)]
        return []

    def agrees(plan: dict[str, Any], cert: dict[str, Any]) -> bool:
        # Level, mark and edition are the first three cells of this record.
        domains = cert["hint"][2][1][:3]
        listed = domains[2] == [0, [1, 2, 3, 4]]
        expected = [(6, False, None), (6, False, None), (4, listed, failure if listed else None)]
        reported = [(n["values"], n["listed"], n["without"]) for n in plan["numbers"]]
        moves = [(m[1][1], len(m[2])) for m in splits(cert["step"])]
        return (domains[:2] == [[1], [1]] and (listed or domains[2] == [1])
                and reported == expected and f"single={4 if listed else 0}" in plan["options"]
                and moves == ([(2, 4)] if listed else []) and plan["cases"]["step"]["values"] == len(moves))

    def proved(at: str, q: Request, order: slice = slice(None), scope: str = "full") -> tuple[dict[str, Any], dict[str, Any]]:
        with mock.patch.object(propose, "splits", lambda common, parts: honest(common, parts)[order]):
            r = attempt(q, b.paths, at)
        need((r["outcome"], r.get("scope"), r.get("claim")) == ("safe", scope, "safety"),
             f"{at}: {r['outcome']} {r.get('scope')} {r['detail']}")
        directory = b.paths["out"] / at
        proof = directory / "proof/request_five"
        plan = json.loads((directory / "strategy.json").read_text())
        cert = json.loads((proof / "cert.json").read_text())
        need(agrees(plan, cert) and r["split"] == " ".join(plan["options"])
             and json.loads((directory / "proposal.json").read_text())["options"] == plan["options"]
             and plan["cases"] == propose.asked((proof / "hint.log").read_text()),
             f"{at}: listing and split counts match the audited certificate: {plan['numbers']}, {plan['cases']}")
        # The first arm (fill) takes one fresh integer, not one branch per amount.
        run = cert["step"][2]
        need(plan["drawn"] == dict(taken="whole", without=None) and "drawn=1" in plan["options"]
             and run[0] == 1 and run[1][0][0] == 3, f"{at}: the amount stays whole")
        return plan, cert

    # Since d0fd47eed5, slotBounds can check Kept(edition) against the complete
    # unary payload interval. The slip itself is still a finite cell.
    first, cert = proved("in_order", request)
    whole, edition, all_values = first["trail"][0][1]
    closed = ["declared", 0, "closed"]
    need(first["trail"][0][0] == "ways" and first["options"] == whole and "single=0" in whole
         and "single=4" in edition and "single=7" in all_values and "drawn=0" in all_values
         and first["trail"][1:] == [closed],
         "the whole choice closes before any listing")
    last, reverse = proved("values_first", request, slice(None, None, -1))
    removals = [["unlisted", key, None] for key in ("0", "1", "2", "drawn")]
    need(last["trail"] == [["ways", [all_values, edition, whole]], closed, *removals]
         and last["options"] == whole and reverse == cert, "reversing the choices removes every unnecessary listing")
    only, unsplit = proved("never_listed", request, slice(1))
    need(only["trail"] == [["ways", [whole]], closed] and only["options"] == whole and unsplit == cert,
         "the same proof closes with only the whole choice")

    ordered = text.replace("impl State {", """impl State {
    fn ordered(self) -> Bool { self.mark <= self.level }""")
    ordered = ordered.replace("model five {", "model five {\n    inductive = [State::ordered];")
    direct, _ = proved("ordered", b.request("ordered", {"gauge": ordered}, "five"), scope="projected inductive@0")
    need(direct["trail"] == [first["trail"][0], ["ways", [edition, whole, all_values]], ["compact", "closed"],
                             ["unlisted", "2", None]] and direct["options"] == whole,
         "the source argument closes with the edition listed, then removes it")

    # A second payload prevents the unary interval rule from discharging the landing.
    pair = text.replace("Kept(Edition)", "Kept(Edition, Bool)").replace("Kept(self.edition)", "Kept(self.edition, true)")
    paired = b.request("paired", {"gauge": pair}, "five")
    plan, listed = proved("paired", paired)
    made = b.paths["out"] / "paired"
    lost = json.loads((made / "request_five/smaller.json.failure").read_text())
    need(plan["trail"][0][0] == "ways" and "single=0" in plan["trail"][0][1][0]
         and plan["trail"][1:] == [["declared", 0, "no-witness"], ["declared", 1, "closed"], ["unlisted", "2", failure]]
         and plan["options"] == plan["trail"][0][1][1] and "single=4" in plan["options"]
         and (lost["phase"], lost["obligation"]) == ("step", "a cell leaves its domain"),
         "removing the edition listing fails at the step into a paired slip")
    with mock.patch.object(propose, "splits", lambda common, parts: honest(common, parts)[:1]):
        r = attempt(paired, b.paths, "paired_whole")
    need((r["outcome"], r["kind"], r["detail"]) == ("open", "no-witness", "step: a cell leaves its domain"),
         "the paired slip stays open with only the whole choice")

    # Change the report alone, then the proof alone. Keep the original audited files intact.
    false_report = json.loads((made / "strategy.json").read_text())
    false_report["numbers"][2]["listed"] = False
    need(not agrees(false_report, listed), "a hidden listing disagrees with the certificate")
    proof = made / "proof/request_five"
    missing = json.loads((proof / "cert.json").read_text())
    move, = splits(missing["step"])
    move[:] = move[2][0]  # replace the four-way split with its first branch
    need(not agrees(plan, missing), "a missing edition split disagrees with the report")
    proposal = Proposal(**json.loads((made / "proposal.json").read_text()))
    row = dict(entry="mutation.spock", model=paired.model, exclusions=proposal.exclusions,
               constraints=proposal.constraints, states="-", options=" ".join(proposal.options))
    model = propose.prover(proposal, paired)(row, b.paths)
    model.graph("graph.json")
    shutil.copy(proof / "cert.json", model.dir)
    model.data()
    (model.dir / "missing.json").write_text(json.dumps(missing))
    model.module("Missing", f"""import Data
{propose.prove["HEADER"]}
noncomputable def missing : StepCert := sym% "missing.json" "step"
example : stepCheck context hint step = true := kernel_rfl%
example : stepCheck context hint missing = false := kernel_rfl%
""")
    print("kernel checked the original step and refused the step without the edition split")
    return cert


def numbers(b: Bench) -> None:
    """A number has its values listed only where a proof needs that, and the receipt says what fails without."""
    text = source("thermostat")
    r = attempt(b.request("stations", {"thermostat": text}, "display"), b.paths, "stations")
    need((r["outcome"], r.get("scope")) == ("safe", "full"), f"all temperature differences fit: {r['outcome']} {r['detail'][:120]}")
    plan = json.loads((b.paths["out"] / "stations/strategy.json").read_text())
    # Two comparisons per update and one per station on shutdown.
    step = plan["cases"]["step"]
    need(step["compared"] <= 3 * 6 and not step["values"], f"compare the six stations independently: {step}")
    smaller = text.replace("<= 60", "<= (if self.online { 60 } else { 59 })")
    r = attempt(b.request("shutdown", {"thermostat": smaller}, "display"), b.paths, "shutdown")
    outside = r["outcome"] == "open" and "outside the constraints" in r.get("last_failed", "")
    need(outside or r["outcome"] == "violation", f"shutdown still owes the display assertion: {r['outcome']} {r.get('last_failed')}")
    visible = smaller.replace("constraints = [State::working];", "")
    r = attempt(b.request("visible", {"thermostat": visible}, "display"), b.paths, "visible")
    need(r["outcome"] == "violation", f"the same fault on an admitted step has a replayed run: {r['outcome']}")

    cert = gauge_proofs(b)

    # An arithmetic contradiction pairs weights with facts in order. Only the unused suffix can go.
    def weights(term: Any) -> list[list[int]]:
        match term:
            case [0 | 1, [3, list() as ws], []]:  # Cert.move or Case.move with Move.absurd
                return [ws]
            case list():
                return [ws for child in term for ws in weights(child)]
        return []

    rows = weights(cert["step"])
    need(any(row and row[0] and row[-1] and 0 in row[1:-1] for row in rows), "the proof skips a fact between two used facts")
    need(all(not row or row[-1] for row in rows), f"no trailing zero weights in the step proof: {rows}")

    meter = source("sensor")
    plan = b.proposed("meter", b.request("meter", {"sensor": meter}, "calibrate"))
    step = plan["cases"]["step"]
    need(not step["compared"] and not step["values"], f"an offline reading needs no comparison or split: {step}")
    live = meter.replace("offline: true", "offline: false")
    r = attempt(b.request("live", {"sensor": live}, "calibrate"), b.paths, "live")
    need(r["outcome"] == "violation", f"an out-of-band reading while online breaks the assertion: {r['outcome']}")


def needless(b: Bench) -> None:
    """A proof keeps no clause that it does not need, and says of every state what is true of every state. The audit for general
    proofs, which is not this lane's, refuses the same model if all clauses stay."""
    audits, plain, made = GENERAL["Audits"](b.paths), propose.prover, []

    def prover(proposal: Proposal, request: Request) -> type:
        class Kept(plain(proposal, request)):  # type: ignore[misc]
            def __init__(self, *args: Any) -> None:
                super().__init__(*args)
                made.append(self)
        return Kept

    def judged(at: str) -> tuple[list[Any], str, list[str]]:
        receipt = attempt(b.request(at, {"parcel": source("parcel")}, "three"), b.paths, at)
        need((receipt["outcome"], receipt.get("scope")) == ("safe", "full"), f"{at}: a proof ({receipt['detail'][:120]})")
        clauses = json.loads((b.paths["out"] / at / "strategy.json").read_text())["invariants"]
        said = audits.report(made[-1], "General", "Proof", "result")
        return clauses, said["verdict"], said["reasons"]

    with mock.patch.object(propose, "prover", prover):
        clauses, verdict, reasons = judged("needed")
        need([(kind, "while" in what) for kind, what in clauses] == [("bound", False)], f"one plain bound is left: {clauses}")
        need(verdict == "general", f"the proof is general: {verdict} {reasons}")
        # Every candidate goes to the writer at once, and what is not needed stays.
        with mock.patch.object(Auto, "fewer_", lambda auto, clauses, more, ranks: clauses), \
                mock.patch.object(Auto, "awake", lambda auto: auto.at(auto.frame)):
            clauses, verdict, _ = judged("all_kept")
        need(len(clauses) > 1 and verdict == "enumerated", f"with all {len(clauses)} clauses it is not: {verdict}")


def wide(b: Bench) -> None:
    """A finite sample proposes values, and every successor must still fit."""
    text = source("parcel_tag")
    request = b.request("tags", {"tags": text}, "stamped")
    result = attempt(request, b.paths, "both")
    need((result["outcome"], result.get("scope")) == ("safe", "full"),
         f"option and set of integers: {result['kind']} {result['detail']}")

    # A start shows only None and a single set member. The first step can introduce both a
    # new tag and a new member. Neither missing value may be assumed away.
    partial = b.request("partial", {"tags": text.replace("seen: {}", "seen: {-2}")}, "stamped")
    short = replace(propose.POLICY, states=1, broad=1, walks=0)
    missed = attempt(partial, b.paths, "missed", policy=short)
    need(missed["sample"] == 1 and missed["outcome"] == "open" and missed["first_failed"] != "-",
         f"successor outside the sample: {missed['outcome']} {missed['detail']}")

    over = attempt(request, b.paths, "limit", policy=replace(propose.POLICY, most=2, few=2))
    need(over["kind"] == "unsupported" and "more than 2 observed values" in over["detail"],
         f"the third tag exceeds the same cap: {over['detail']}")

    # The two fields share their type, but each takes just two values.
    separate = text.replace("tag: Option<Int>,", "tag: Option<Int>, last: Option<Int>,")
    separate = separate.replace("tag: None,", "tag: None, last: None,").replace(
        "tag: Some(i),", "tag: Some(17), last: Some(-2),").replace("self.seen | {i}", "self.seen | {17, i}")
    fields = b.request("fields", {"fields": separate}, "stamped")
    result = attempt(fields, b.paths, "distinct", policy=replace(propose.POLICY, most=2, few=2))
    need(result["outcome"] == "safe", f"two independent tag domains: {result['kind']} {result['detail']}")


def initial_keys(b: Bench) -> None:
    """The sample can miss a key of a later start even when the reader saw the whole initial domain."""
    text = source("permits")
    broken = attempt(b.request("broken", {"permits": text}, "broken"), b.paths, "broken")
    need(broken["outcome"] == "violation", f"issuing a restricted permit: {broken['outcome']} {broken['detail']}")
    valid = attempt(b.request("valid", {"permits": text}, "valid"), b.paths, "valid")
    need((valid["outcome"], valid.get("scope"), valid.get("origins")) == ("safe", "full", "declared 1"),
         f"key first seen at a late start: {valid['outcome']} {valid['detail']}")

    # The union of keys alone would miss a later start that has fewer entries.
    missing = text.replace("{2 -> false}", "{}")
    request = b.request("missing", {"permits": missing}, "valid")
    result = attempt(request, b.paths, "missing", prove_it=False)
    need((result["outcome"], result.get("origins")) == ("proposed", "declared 1"),
         f"key absent at a late start: {result['outcome']} {result['detail']}")


def growing(b: Bench) -> None:
    """The sample may suggest keys or prefixes but cannot exclude a later insertion."""
    for file, model, size in (("registry", "reserved", 2), ("append", "ordered", 10)):
        request = b.request(file, {file: source(file)}, model)
        complete = attempt(request, b.paths, f"{file}_full")
        need((complete["outcome"], complete.get("scope")) == ("safe", "full"),
             f"{file}: {complete['outcome']} {complete['detail']}")
        partial = replace(propose.POLICY, states=size, broad=size, walks=0)
        missed = attempt(request, b.paths, f"{file}_short", policy=partial)
        need(missed["sample"] == size and missed["outcome"] == "open" and missed["first_failed"] != "-",
             f"{file}: successor beyond the sample: {missed['outcome']} {missed['detail']}")

    cleared = b.request("cleared", {"registry": source("registry")}, "cleared")
    result = attempt(cleared, b.paths, "reset")
    need((result["outcome"], result.get("scope")) == ("safe", "full"),
         f"removing an initial key: {result['outcome']} {result['detail']}")


def ratios(b: Bench) -> None:
    """Prove a relation through the step, and replay a change that breaks the bound."""
    text = source("meters")
    request = b.request("meters", {"meters": text}, "below")
    result = attempt(request, b.paths, "scaled")
    need((result["outcome"], result.get("scope")) == ("safe", "full"),
         f"proportional meters: {result['outcome']} {result['detail']}")
    drift = text.replace("right + 1.5", "right + 2.0")
    changed = attempt(b.request("drift", {"drift": drift}, "below"), b.paths, "different")
    need(changed["outcome"] == "violation", f"faster meter: {changed['outcome']} {changed['detail']}")

    pulses = source("dose")
    dose = b.request("dose", {"dose": pulses}, "pump")
    pump = attempt(dose, b.paths, "pulses")
    need((pump["outcome"], pump.get("scope")) == ("safe", "full"),
         f"variable amount per pulse: {pump['outcome']} {pump['detail']}")
    uniform = pulses.replace("{2, 5}", "{2}").replace("self.total <= 3.0", "self.pulses != 3 || self.total == 1.2")
    fixed = attempt(b.request("fixed", {"fixed": uniform}, "pump"), b.paths, "uniform")
    need((fixed["outcome"], fixed.get("scope")) == ("safe", "full"),
         f"constant amount per pulse: {fixed['outcome']} {fixed['detail']}")


def division(b: Bench) -> None:
    """A step with a remainder preserves its range but can escape a smaller one."""
    request = b.request("remainder", {"wheel": source("wheel")}, "rotate")
    auto = Auto(request, b.paths)
    done = auto.probe("relative", "graph.json", request.model, "graph.json", request.model, "-")
    answers = [json.loads(line) for line in done.said.splitlines() if line.startswith("{")]
    need(done.code == 0 and [a["status"] for a in answers] == ["preserved", "lost"],
         f"reason about the remainder in both directions: {done.said.strip()}")


def floating(b: Bench) -> None:
    """Replay a proof whose predicates and updates contain IEEE operations and a cast."""
    request = b.request("gain", {"gain": source("gain")}, "amplify")
    result = attempt(request, b.paths, "replay")
    need((result["outcome"], result.get("scope")) == ("safe", "full"),
         f"floating point certificate: {result['kind']} {result['detail']}")


def withheld(b: Bench) -> None:
    """A proposal opens nothing of the repository, whoever asks."""
    honest, sym = Auto.read, propose.SYM
    for path in (sym / "targets.tsv", sym / "open.tsv", next((sym / "hints").glob("*.spock")), next((sym / "templates").iterdir()),
                 MODELS / "lease.spock", propose.synth.HERE / "receipts.tsv"):
        def peek(auto: Auto, path: Path = path) -> None:
            path.read_text()
            honest(auto)

        at = f"peek_{path.stem}_{path.parent.name}"
        with mock.patch.object(Auto, "read", peek):
            try:
                attempt(b.request(at, {"lease": source("lease")}, "six"), b.paths, at, prove_it=False)
            except PermissionError as e:
                need("withheld from a proposal" in str(e), f"{path.name} cannot be opened while a proposal is made")
            else:
                need(False, f"{path.name} was opened")


def broken(b: Bench) -> None:
    """A part of a request that is false is left out of the claim, and the claim says so."""
    yard = source("docks").replace("if self.loads[self.front] < self.limit", "if self.loads[self.front] >= self.limit")
    receipt = attempt(b.request("overload", {"docks": yard}, "shifts"), b.paths, "overload")
    need(receipt["outcome"] == "violation", "unloading the wrong crates violates the inspection rule")

    text, spec = source("bulletin"), source("bulletin_spec")
    for at, old, new, left in (
            ("backward", "self.read[r] <= next.read[r]", "self.read[r] >= next.read[r]", "step_properties"),
            ("misread", "bulletin_spec::State { edition: self.edition }", "bulletin_spec::State { edition: 30 - self.edition }",
             "refines")):
        need(text.count(old) == 1, f"{at}: the part is there once")
        receipt = attempt(b.request(at, {"bulletin": text.replace(old, new), "bulletin_spec": spec}, "three"), b.paths, at)
        scope = receipt.get("scope", "-")
        need(receipt["outcome"] == "safe" and scope.startswith("projected ") and left in scope,
             f"{at}: the proof leaves out {left} ({receipt['outcome']}, {scope}, {receipt['detail'][:120]})")
    # The run that refutes a model is a claim too, and it has to say which refinement it does not judge.
    old, new = "read: self.read.update(r, self.edition)", "read: self.read.update(r, 30)"
    need(text.count(old) == 1, "ahead: the part is there once")
    receipt = attempt(b.request("ahead", {"bulletin": text.replace(old, new), "bulletin_spec": spec}, "three"), b.paths, "ahead")
    need(receipt["outcome"] == "violation", f"ahead: a model with a refinement is refuted ({receipt['outcome']}, {receipt['detail'][:120]})")


def forged(b: Bench) -> None:
    """Whatever a proposal says of itself, only the kernel and the audit make a result."""
    text = source("lease")
    request = b.request("forged", {"lease": text}, "six")
    made = attempt(request, b.paths, "forged", prove_it=False)
    need(made["outcome"] == "proposed", "there is a proposal to change")
    honest = Proposal(**json.loads((b.paths["out"] / "forged/proposal.json").read_text()))
    weak = json.loads(json.dumps(honest.__dict__))
    weak["hint_graph"] = json.loads(request.graph)
    weak["hint"] = "six"
    record, _ = final(request, Proposal(**weak), b.paths, b.paths["out"] / "weak")
    need(record["outcome"] == "open", f"without its clauses it proves nothing: {record['detail'][:120]}")
    wrong = b.request("wrong", {"lease": text}, "careless")
    record, _ = final(wrong, Proposal(**{**honest.__dict__, "model": "careless"}), b.paths, b.paths["out"] / "wrong")
    need(record["outcome"] == "open", f"given to the broken model it proves nothing: {record['detail'][:120]}")
    text, spec = source("bulletin").replace("self.read[r] <= next.read[r]", "self.read[r] >= next.read[r]"), source("bulletin_spec")
    request = b.request("over", {"bulletin": text, "bulletin_spec": spec}, "three")
    need(attempt(request, b.paths, "over", prove_it=False)["outcome"] == "proposed", "a projected proposal is made")
    over = json.loads((b.paths["out"] / "over/proposal.json").read_text())
    need(over["exclusions"] != "-", "it leaves something out")
    record, _ = final(request, Proposal(**{**over, "exclusions": "-", "open": "-"}), b.paths, b.paths["out"] / "overclaimed")
    need(record["outcome"] == "open", f"called full it proves nothing: {record['detail'][:120]}")


def partial(b: Bench) -> None:
    """A proof does not need a sample that has every state. These get at most 40 and some that the search learns. In the 40 of `launch`
    nothing has lifted off, so what holds after that has to come from the clause that nothing ever does."""
    corpus = Path(propose.REPOSITORY) / "spock/specs"
    for file, model in ((MODELS / "brewery.spock", "small"), (MODELS / "library.spock", "two"), (MODELS / "launch.spock", "five"),
                        (corpus / "bakery.spock", "two_procs")):
        r = attempt(Request(graph_of(b.paths["dump"], file), model), b.paths, f"{file.stem}_{model}", policy=SMALL)
        need((r["outcome"], r.get("scope"), r["sample_all"]) == ("safe", "full", "no"),
             f"{file.stem}::{model}: {r['outcome']} from {r['sample']} states, all of them: {r['sample_all']} ({r.get('origins')}, {r['detail'][:80]})")


def large_step(b: Bench, proposal: Proposal, request: Request, proof: Path) -> None:
    """A shallow certificate with many different subterms must load. Its missing group must still fail."""
    row = dict(entry="request.spock", model=request.model, exclusions=proposal.exclusions,
               constraints=proposal.constraints, states="-", options=" ".join(proposal.options))
    model = propose.prover(proposal, request)(row, b.paths)
    model.graph("graph.json")
    cert = json.loads((proof / "cert.json").read_text())
    # 256 groups of 256 distinct Cert.hole terms. The root refers past the last group.
    cert["step"][2] = [8, 256]
    cert["step"][3] = [[[8, 0], [[8, 256 * i + j] for j in range(256)]] for i in range(256)]
    (model.dir / "cert.json").write_text(json.dumps(cert))
    model.data()
    model.module("Missing", f"""import Data
{propose.prove["HEADER"]}
example : step.subs.length = 256 := kernel_rfl%
example : stepRun context hint step 0 256 0 256 = false := kernel_rfl%
""")


def kernel(b: Bench) -> None:
    """The honest certificate of one model, for a broken one. The writer would refuse, so here it does not run."""
    plain = propose.prover
    for file, good, bad in (("odometer", "capped", "endless"), ("lease", "six", "careless")):
        graph = graph_of(b.paths["dump"], MODELS / f"{file}.spock")
        need(attempt(Request(graph, good), b.paths, f"{file}_{good}")["outcome"] == "safe", f"{file}::{good} has a proof")
        made = b.paths["out"] / f"{file}_{good}"
        proof = next((made / "proof").iterdir())

        def prover(proposal: Proposal, request: Request, proof: Path = proof) -> type:
            class Copied(plain(proposal, request)):  # type: ignore[misc]
                def hint(self) -> None:
                    self.graph("graph.json")
                    self.graph("hint")
                    shutil.copy(proof / "cert.json", self.dir / "cert.json")
                    row = next(x.split("\t") for x in (proof / "hint.log").read_text().splitlines() if x.startswith("cells\t"))
                    self.record.update(zip(row[::2], row[1::2]), hint_s="0", cert_kb=0)
            return Copied

        honest = Proposal(**json.loads((made / "proposal.json").read_text()))
        large_step(b, honest, Request(graph, good), proof)
        with mock.patch.object(propose, "prover", prover):
            again, _ = final(Request(graph, good), honest, b.paths, b.paths["out"] / f"{file}_again")
            wrong, _ = final(Request(graph, bad), Proposal(**{**honest.__dict__, "model": bad}), b.paths, b.paths["out"] / f"{file}_wrong")
        need(again["outcome"] == "safe", f"{file}::{good}: a copied certificate still passes, so the copy is no reason to fail")
        need(wrong["outcome"] == "open" and "(kernel)" in str(wrong["detail"]),
             f"{file}::{bad}: the kernel refuses it: {str(wrong['detail'])[-160:]}")


def environment(b: Bench) -> None:
    """SAMPLE and JOBS are for whoever measures `prove.py`. They change nothing here, for a proof and for a ranking."""
    out = b.paths["out"] / "asked"
    told = dict(os.environ, SAMPLE="1", JOBS="3")
    models = [f"{MODELS / 'purses.spock'}::four", f"{MODELS / 'kiln.spock'}::tall"]
    subprocess.run([sys.executable, "-B", HERE / "propose.py", b.paths["build"], out, b.paths["lean"], b.paths["dump"], b.paths["native"],
                    *models], env=told, capture_output=True)
    with (out / "results.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            need((r["outcome"], r["policy"]) == ("safe", propose.DIGEST[:16]), f"{r['model']} with SAMPLE=1 and JOBS=3: {r['outcome']}")
    for module in (propose.prove["Model"], propose.rank["Ranking"].__mro__[1]):
        module.run.__globals__.update(SAMPLE=1, JOBS=3)
    attempt(b.request("pinned", {"purses": source("purses")}, "four"), b.paths, "pinned")
    for module in (propose.prove["Model"], propose.rank["Ranking"].__mro__[1]):
        found = {k: module.run.__globals__[k] for k in ("SAMPLE", "JOBS")}
        need(found == dict(SAMPLE=0, JOBS=1), f"a proof runs with {found}")


def spent(b: Bench) -> None:
    """A run that fails, found when no CPU time is left to replay it. That is no refutation, and no crash."""
    honest = Auto.load

    def load(auto: Auto) -> None:
        try:
            honest(auto)
        finally:
            auto.budget.limit = 0.0

    with mock.patch.object(Auto, "load", load):
        r = attempt(b.request("late", {"odometer": source("odometer")}, "nearly"), b.paths, "late")
    need((r["outcome"], r["kind"]) == ("open", "budget"), f"a replay without time left: {r['outcome']}, {r['detail']}")


def panels(b: Bench) -> None:
    """Each bank fits in one piece. Testing a lamp before choosing a bank duplicates the other bank's proof."""
    text = source("panels")
    for model in ("display", "meter"):
        r = attempt(b.request(model, {"panels": text}, model), b.paths, model)
        need((r["outcome"], r.get("scope")) == ("safe", "full"), f"{model} fits: {r['outcome']} {r['detail'][:120]}")
        cert = json.loads((b.paths["out"] / model / f"request_{model}" / "discovery.json").read_text())
        pieces = sum(len(parts) for _, (_, parts) in cert["stepParts"])
        need(pieces <= 2, f"{model} needs at most one step piece per bank, got {pieces}")

    smaller = text.replace("self.lit() <= 7", "self.lit() <= 6")
    r = attempt(b.request("short", {"panels": smaller}, "display"), b.paths, "short")
    need(r["outcome"] == "violation", f"the full bank overflows the smaller display: {r['outcome']}")


def ranking(b: Bench) -> None:
    """A ranking alone needs only the safety certificate already found in discovery."""
    r = attempt(b.request("one", {"kiln": source("kiln")}, "tall"), b.paths, "one", prove_it=False)
    log = b.paths["out"] / "one" / "request_tall" / "log.jsonl"
    written = sum(json.loads(line)["event"] == "certificate" for line in log.read_text().splitlines())
    need(r.get("claim") == "ranking" and r["scope"] == "full" and written == 1,
         f"full ranking with one safety certificate: {r.get('claim')}, {written} written")

    # Trying a false step property discards the first certificate. The ranking still holds.
    text = source("kiln").replace("impl State {", "impl State { fn steady(self, next: State) -> Bool { self.heat == next.heat }")
    text = text.replace("model tall {", "model tall { step_properties = [State::steady];")
    r = attempt(b.request("steady", {"kiln": text}, "tall"), b.paths, "steady")
    need(r["outcome"] == "safe" and r["claim"] == "ranking" and "step_properties" in r["scope"],
         f"ranking after a rejected step property: {r['outcome']}, {r.get('scope')}, {r['detail'][:120]}")


def unaudited(b: Bench) -> None:
    """A ranking has an audit of its own. Without what it says there is no `safe`."""
    plain = propose.prover

    def prover(proposal: Proposal, request: Request) -> type:
        class Silent(plain(proposal, request)):  # type: ignore[misc]
            def module(self, name: str, text: str) -> str:
                if name != "RankProofAudit":
                    return super().module(name, text)
                (self.dir / f"{name}.log").write_text((self.dir / "ProofAudit.log").read_text())
                return ""
        return Silent

    with mock.patch.object(propose, "prover", prover):
        r = attempt(b.request("silent", {"kiln": source("kiln")}, "tall"), b.paths, "silent")
    need(r["claim"] == "ranking" and r["outcome"] == "open" and "RANKED result" in r["detail"],
         f"a ranking without its audit: {r['outcome']}, {r['detail']}")


def dealt(b: Bench) -> None:
    """A start that gives each key a value is one case, with `any` and with `one_of`, and the audit finds no other list in the proof.
    With the 64 ways written out, the starts are the only thing that it refuses."""
    audits, plain, made = runpy.run_path(str(HERE.parent / "general.py"))["Audits"], propose.prover, []

    def prover(proposal: Proposal, request: Request) -> type:
        class Kept(plain(proposal, request)):  # type: ignore[misc]
            def __init__(self, *args: Any, **more: Any) -> None:
                super().__init__(*args, **more)
                made.append(self)
        return Kept

    for model in ("six", "lots"):
        with mock.patch.object(propose, "prover", prover):
            r = attempt(b.request(f"jury_{model}", {"jury": source("jury")}, model), b.paths, model)
        need(r["outcome"] == "safe", f"jury::{model}: {r['outcome']} {r['detail']}")
        said = audits(b.paths).report(made[-1], "General", "Proof", "result")
        need((said["form_general"], said["starts"]) == (True, 0), f"jury::{model}: general, from {said['runs'].get('start')} start: {said['reasons']}")
    # Two choices among a few values, which make six starts. The audit still has reasons about the steps of this small model.
    with mock.patch.object(propose, "prover", prover):
        r = attempt(b.request("supper_six", {"supper": source("supper")}, "six"), b.paths, "supper")
    need(r["outcome"] == "safe", f"supper::six: {r['outcome']} {r['detail']}")
    said = audits(b.paths).report(made[-1], "General", "Proof", "result")
    need((said["runs"]["start"], said["starts"]) == (1, 0), f"supper::six: {said['runs']['start']} start")

    # The hour hand can start at any hour. Its finite cell never needs to split.
    clock = Path(propose.REPOSITORY) / "spock/specs/hour_clock.spock"
    with mock.patch.object(propose, "prover", prover):
        r = attempt(Request(graph_of(b.paths["dump"], clock), "hc"), b.paths, "clock")
    need(r["outcome"] == "safe", f"hour_clock::hc: {r['outcome']} {r['detail']}")
    said = audits(b.paths).report(made[-1], "General", "Proof", "result")
    need(said["verdict"] == "general" and said["form_general"],
         f"hour_clock::hc: {said['verdict']} {said['reasons']}")


ALL: dict[str, Callable[[Bench], None]] = {f.__name__: f for f in (withheld, invariance, inductive, forwarded, keyed, numbers, needless, wide, initial_keys, growing, ratios,
                                                                  division, floating, broken, forged,
                                                                  kernel, partial, environment, spent, panels, ranking, unaudited, dealt, buffers, removals, records, guarded, resume, settles)}


def main() -> None:
    paths = propose.setting(sys.argv[1:6])
    paths["out"].mkdir(parents=True)
    for name in sys.argv[6:] or ALL:
        (paths["out"] / name).mkdir()
        ALL[name](Bench({**paths, "out": paths["out"] / name}))
    print(f"{COUNT} controls passed, policy {propose.DIGEST[:16]}")


if __name__ == "__main__":
    main()
