"""Score one strict certified run: `check --experimental-certified-run --experimental-require-certification`.

The archived proof-only report contract (`proof_only_v2/driver_report.py`) requires
`engine == "not_run"`, so it cannot read a run whose certificate is bound to an actual engine
search. This scorer reads the strict consumer's own output instead: the envelope
`certified_strict::search::run` prints (spock/crates/spock/src/certified_strict/search.rs at the
commit that built the installed checker) around a `ReportRecord`
(spock_report/src/evidence/wire.rs) and the checker's `vrai.rust-search-claim/1` reply.

Exit contract: 0 certified, 1 certified violation, 15 incomplete (including an unsupported
search or capture only), 150 evidence failure. Only 0 and 1 are answers, and only when the report,
the claim and the engine's own report agree with each other and with the identity asked for.
Anything else scores as a refusal class, never as success. A reading that does not fit the
contract is a verifier failure, never a refusal.

Two flavors, each scored only with the installation that prints it. `b3` is the installed
envelope above (a `claim`, scope `source_model`). `legacy` is the strict envelope of the
in-tree consumer (`certified_strict.rs`): no `claim`, scope `typed_model`, the same report.
The caller passes the tool pins of the installation it ran; a report whose identity names other
tools is never an answer.

Every `# guard:` line is one check whose removal `strict_controls.py` must turn red.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import PurePosixPath
import re
from typing import Any

from inventory import GraphFile
from rows import Outcome, Status, Verdict

VERDICTS = {0: "certified", 1: "certified_violation", 15: "incomplete", 150: "evidence_failure"}
ENVELOPE = frozenset({"verdict", "exit", "invocation", "files", "evidence", "engine", "error"})
REPORT_SCHEMA = "vrai.evidence-report/1"
CLAIM_SCHEMA = "vrai.rust-search-claim/1"
ENGINE_EXIT = {0: 0, 1: 12}  # the engine's exit behind each certified answer
CAPTURE_ONLY = "experimental Rust capture only"
NESTED = "unsupported: nested action continuation (Rust and IR evaluator order, #608)"
DEADLOCK_CLOSURE = "no reviewed deadlock-enabled closure proof for this source and model"
DEADLOCK_REPLAY = "no reviewed deadlock-enabled replay for this installation, source and outcome"
WITHHELD = {NESTED: (0, 12), DEADLOCK_CLOSURE: (0,), DEADLOCK_REPLAY: (11, 12)}
SHA256 = re.compile("[0-9a-f]{64}")

# An installation that cannot run the verifier it names. Never an answer about the model. These
# are the messages `Frozen::new` and `Checker::load` raise first, so they open the error: a loader
# diagnostic or a verifier log that merely mentions one of them is not a damaged installation.
DAMAGED = re.compile(
    r"(invalid installed tool|checker without a compiled installation pin|checker manifest differs"
    r"|checker input changed|verifier file set changed|invalid checker directory"
    r"|missing interpreter pin|indirect verifier input|installation changed|missing tool"
    r"|tool [\w.-]+: |(No such file or directory|Permission denied|Not a directory) \(os error)")
# A model the certified path does not take: refused before or after the search, no verdict.
REFUSED = re.compile(
    r"outside the explicit invariant capture slice|unsupported engine-linked option"
    r"|unsupported outcome or conflicting search exit|unsupported invocation")
# The installed checker's Lean guard could not sample the host (`ps` stalled under load). The model
# was not judged either way.
HOST = re.compile(r"TimeoutExpired: Command '\('/bin/ps'")
# The checker's first process refused the input before any proof ran: a gate on the model, not a failed proof.
READINESS = re.compile(r"B1/B2 verifier Some\(1\): RustSearchReadiness exit 1: \S+: error: ([^\n]*)")
LOAD = re.compile(r"(the model did not load|the graph did not read)")
BUDGET = re.compile(r"deadline|timed out|time limit|exceeded", re.I)
REJECTED = re.compile(r"B1/B2 verifier|source claim rejected|source report rejected|reply differs"
                      r"|checked conclusion contradicts|wrong closure count|replay does not identify"
                      r"|certification not accepted|staged (digest|bytes) changed|source verdict withheld")


class Contract(ValueError):
    """The output does not fit the strict certified-run contract."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise Contract(message)


@dataclass(frozen=True)
class Strict:
    outcome: Outcome
    verdict: Verdict | None
    failing: str | None
    requests: dict[str, Status]
    detail: str
    engine_exit: int | None = None  # what the Rust engine did inside the run, when it printed


def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate key")
    return result


def parse(stdout: bytes) -> dict[str, Any]:
    try:
        value = json.loads(stdout, object_pairs_hook=unique)
    except ValueError as error:
        if isinstance(error, Contract):
            raise
        raise Contract(f"not JSON: {error}") from None
    require(isinstance(value, dict), "not an object")
    return value


FLAVORS = ("b3", "legacy")
SCOPE = {"b3": "source_model", "legacy": "typed_model"}
KINDS = {"invariant": "invariants", "step_property": "step_properties", "temporal": "properties",
         "assumption": "assumptions"}


def request_name(key: dict[str, Any], flavor: str = "b3") -> str:
    require(flavor == "legacy" or key.get("kind") == "invariant",
            "this flavor certifies only invariant requests")  # guard: b3_invariants_only
    require(key.get("kind") in KINDS and isinstance(key.get("name"), str) and type(key.get("occurrence")) is int,
            "claim key is not a request this flavor certifies")
    return f"{KINDS[key['kind']]}[{key['occurrence']}]:{key['name']}"


def certified(envelope: dict[str, Any], code: int, requests: tuple[str, ...], entry: str, model: str,
              pins: dict[str, str], flavor: str) -> Strict:
    """An exit 0 or 1 envelope, accepted only when every part names the same run and answer."""
    report, claim, engine = envelope["evidence"], envelope.get("claim"), envelope["engine"]
    b3 = flavor == "b3"
    require(envelope["error"] is None, "an answer carries an error")  # guard: answer_without_error
    require(isinstance(report, dict) and isinstance(engine, dict) and (isinstance(claim, dict) if b3 else claim is None),
            "an answer lacks its report or engine run, or carries a claim the flavor does not")
    require(report.get("schema") == REPORT_SCHEMA and (not b3 or claim.get("schema") == CLAIM_SCHEMA),
            "unknown report or claim schema")  # guard: schemas
    identity, raw, cert = report["identity"], report["raw"], report["certification"]
    run = envelope["invocation"]
    require(isinstance(run, str) and run == identity["invocation"] and (not b3 or run == claim.get("run")),
            "the report, claim and envelope name different invocations")  # guard: one_invocation
    key_model = identity["model"]
    require(key_model["entry"].rsplit("/", 1)[-1] == entry.rsplit("/", 1)[-1]
            and key_model["binding"] == {"model": model, "bindings": {}} and (not b3 or claim.get("model") == model),
            "the certificate is about another entry or model")  # guard: subject
    require(report["scope"] == "model" and identity["profile"] == "standard",
            "not a whole-model standard run")  # guard: whole_model
    require(cert.get("scope") == SCOPE[flavor],
            "the certificate is not of this flavor's scope")  # guard: scope
    require(identity["certification"] is not None and identity["tools"].get("checker"),
            "no certification from a named checker")  # guard: checker_bound
    require(pins and {k: identity["tools"].get(k) for k in pins} == pins,
            "the report names tools other than the installation that ran")  # guard: tool_pins
    require(raw["cached"] is False and raw["exit"] == ENGINE_EXIT[code] == engine.get("exit"),
            "the engine run behind the certificate is not this answer's search")  # guard: engine_run
    result, public = (claim["result"] if b3 else None), engine.get("report")
    require(isinstance(public, dict) and public.get("model") == model,
            "the engine's report is about another model")  # guard: engine_report
    names = [request_name(c["key"], flavor) for c in report["claims"]]
    require(names == list(requests),
            f"the report's requests are not the inventory's: {names} against {list(requests)}")  # guard: inventory
    certified_status = [c["certified"] for c in report["claims"]]
    if code == 0:
        require(cert["status"] == "safe" and report["outcome"] == "complete"
                and report["engine_outcome"] == "engine_complete", "exit 0 without a complete safe report")  # guard: safe_report
        require(not b3 or (result == {"kind": "closure", "entries": cert["obligations"]}
                           and cert["receipt"] == claim["input"]),
                "the safe certificate is not the checker's closure")  # guard: safe_claim
        require(public["outcome"] == {"kind": "ok"} and (not b3 or public["distinct"] == result["entries"]),
                "the engine's closure is not the one checked")  # guard: safe_engine
        require(all(s == {"status": "established"} for s in certified_status)
                and report["certified_claims"] == report["named_claims"] == len(requests),
                "a request is not certified")  # guard: every_request
        return Strict(Outcome.ENGINE_CERTIFICATE, Verdict.SAFE, None,
                      {r: Status.ESTABLISHED for r in requests},
                      f"{public['distinct']} states, closure checked" if b3 else "typed model certified", 0)
    failing = request_name(cert["key"], flavor)
    require(cert["status"] == "violation" and report["outcome"] == "failure"
            and failing in requests, "exit 1 without a certified violation of a request")  # guard: violation_report
    require(not b3 or (result["kind"] == "invariant" and result["name"] == cert["key"]["name"]
                       and result["occurrence"] == cert["key"]["occurrence"] and cert["receipt"] == claim["input"]),
            "the violation certificate is not the checker's replay")  # guard: violation_claim
    require(public["outcome"] == {"kind": "invariant", "name": cert["key"]["name"]},
            "the engine violated another invariant")  # guard: violation_engine
    statuses = {r: Status.REFUTED if r == failing else Status.OPEN for r in requests}
    refuted = [s == {"status": "refuted"} for r, s in zip(requests, certified_status) if r == failing]
    require(refuted == [True], "the failing request is not refuted")  # guard: refuted_request
    return Strict(Outcome.ENGINE_CERTIFICATE, Verdict.VIOLATION, failing, statuses,
                  f"{result['traceStates']} state trace replayed" if b3 else "typed model violation replayed", 12)


def valid_search(report: dict, code: int) -> bool:
    """Public projection of the unreduced, explicit search in search/observe.rs."""
    distinct, levels = report["distinct"], report["distinct_by_depth"]
    return (type(distinct) is int and distinct > 0 and report["seen_set"] == "plain"
            and report["unchecked"] == [] and "witnesses" not in report
            and isinstance(levels, list) and all(type(n) is int and 0 < n <= distinct for n in levels)
            and all(a < b for a, b in zip(levels, levels[1:]))
            and type(report["depth"]) is int and report["depth"] > 0
            and (code != 0 or (len(levels) == report["depth"] and levels[-1] == distinct))
            and report["expected"] == "ok" and report["warnings"] == []
            and report["passed"] is (code == 0) and report["expectation_matched"] is (code == 0))


def valid_trace(trace: list) -> bool:
    # The public report has named state fields, not the private IR type table.
    # Require the same fields throughout and the initial step before any action.
    for index, step in enumerate(trace):
        if (not isinstance(step, dict) or set(step) != {"action", "args", "state"}
                or not isinstance(step["state"], dict) or not isinstance(step["args"], list)):
            return False
        if index == 0:
            if step["action"] is not None or step["args"]:
                return False
        elif (not isinstance(step["action"], str) or not step["action"]
              or step["state"].keys() != trace[0]["state"].keys()):
            return False
    return True


def withheld(envelope: dict[str, Any], entry: str, model: str, requests: tuple[str, ...],
             graph: tuple[GraphFile, ...] | None) -> None:
    """A completed B3 search refused before verification. No certificate to score."""
    error, engine = envelope["error"], envelope["engine"]
    code, report = engine["exit"], engine["report"]
    require(set(engine) == {"exit", "report"} and type(code) is int and code in WITHHELD[error]
            and report["outcome"]["kind"] == {0: "ok", 11: "deadlock", 12: "invariant"}[code]
            and isinstance(report["trace"], list) and bool(report["trace"]) == (code != 0),
            "refusal contradicts engine result")  # guard: refusal_engine
    require(valid_search(report, code), "incomplete or reduced search")  # guard: refusal_search
    outcome = report["outcome"]
    if code == 12:
        name = outcome.get("name")
        require(set(outcome) == {"kind", "name"} and isinstance(name, str) and name
                and any(re.fullmatch(r"invariants\[[0-9]+\]:" + re.escape(name), key) for key in requests),
                "missing or unrequested invariant")  # guard: refusal_invariant
    else:
        require(set(outcome) == {"kind"}, "unexpected outcome fields")
    trace = report["trace"]
    require(valid_trace(trace) and (not trace or len(trace) == report["depth"]),
            "invalid refusal trace")  # guard: refusal_trace
    # Selection::of without --root uses the nearest spec directory, else the parent.
    path = PurePosixPath(entry)
    root = next((p for p in path.parents if p.name == "spec"), path.parent)
    files = [PurePosixPath(f.path) for f in graph] if graph is not None else [path]
    require(path in files and all(f.is_relative_to(root) for f in files), "invalid assigned source graph")
    require(SHA256.fullmatch(envelope["invocation"]) and report["model"] == model
            and report["spec"] == path.relative_to(root).as_posix()
            and envelope["files"] == sorted(f.relative_to(root).as_posix() for f in files),
            "refusal is about another search")  # guard: refusal_subject
    if error == NESTED:
        order = envelope["order"]
        require(set(order) == {"status", "reason", "ir_sha256", "packet_sha256"}
                and order["status"] == "unsupported" and order["reason"] == "nested_action_continuation"
                and SHA256.fullmatch(order["ir_sha256"]) and SHA256.fullmatch(order["packet_sha256"]),
                "invalid continuation refusal")  # guard: refusal_order


def refused(envelope: dict[str, Any], code: int, requests: tuple[str, ...],
            entry: str, model: str, flavor: str, graph: tuple[GraphFile, ...] | None) -> Strict:
    """Exit 15 or 150: never an answer, and `evidence` must be absent."""
    unrun = {r: Status.NOT_CHECKED for r in requests}
    require(envelope["evidence"] is None and "claim" not in envelope,
            "a refusal carries evidence")  # guard: refusal_has_no_evidence
    error = envelope["error"]
    require(isinstance(error, str) and error != "", "a refusal gives no reason")
    engine = envelope["engine"]
    engine_exit = engine.get("exit") if isinstance(engine, dict) else None
    if code == 15:
        if flavor == "b3" and error in WITHHELD:
            withheld(envelope, entry, model, requests, graph)
            return Strict(Outcome.UNSUPPORTED, None, None, unrun, error, engine_exit)
        require(error.startswith(CAPTURE_ONLY), f"unknown incomplete reason: {error[:120]}")  # guard: capture_only
        # An installation without a sealed verifier observed a run and checked nothing.
        return Strict(Outcome.UNAVAILABLE, None, None, unrun, f"no verifier installed: {error}"[:300], engine_exit)
    text = error[:300]
    if LOAD.match(error):
        return Strict(Outcome.LOAD_FAILURE, None, None, unrun, text, engine_exit)
    if REFUSED.search(error):
        return Strict(Outcome.UNSUPPORTED, None, None, unrun, text, engine_exit)
    gate = READINESS.match(error)
    if gate:  # guard: readiness_gate
        return Strict(Outcome.VERIFIER_FAILURE, None, None, unrun, f"readiness_rejected: {gate[1]}"[:300], engine_exit)
    if HOST.search(error):  # guard: host_guard
        return Strict(Outcome.UNAVAILABLE, None, None, unrun, f"host guard stalled: {text}", engine_exit)
    if REJECTED.search(error):
        return Strict(Outcome.VERIFIER_FAILURE, None, None, unrun, text, engine_exit)
    if DAMAGED.match(error):  # guard: damaged_install
        return Strict(Outcome.UNAVAILABLE, None, None, unrun, f"damaged installation: {text}", engine_exit)
    if BUDGET.search(error):
        return Strict(Outcome.RESOURCE_EXHAUSTED, None, None, {r: Status.OPEN for r in requests}, text, engine_exit)
    return Strict(Outcome.VERIFIER_FAILURE, None, None, unrun, f"unclassified: {text}", engine_exit)


def incomplete(envelope: dict[str, Any], requests: tuple[str, ...], entry: str, model: str,
               pins: dict[str, str], flavor: str) -> Strict:
    """A legacy exit 15: a report assembled and judged incomplete. Never an answer."""
    require(flavor == "legacy", "only the legacy envelope carries a report with exit 15")  # guard: incomplete_legacy_only
    report, engine = envelope["evidence"], envelope["engine"]
    require(isinstance(report, dict) and report.get("schema") == REPORT_SCHEMA and envelope["error"] is None,
            "an incomplete run lacks its report")  # guard: incomplete_report
    identity, cert = report["identity"], report["certification"]
    require(identity["model"]["entry"].rsplit("/", 1)[-1] == entry.rsplit("/", 1)[-1]
            and identity["model"]["binding"] == {"model": model, "bindings": {}},
            "the report is about another entry or model")  # guard: incomplete_subject
    require(report["scope"] in ("model", "subset"), "unknown run scope")  # guard: incomplete_scope
    require(pins and {k: identity["tools"].get(k) for k in pins} == pins,
            "the report names tools other than the installation that ran")  # guard: incomplete_pins
    require([request_name(c["key"], flavor) for c in report["claims"]] == list(requests),
            "the report's requests are not the inventory's")  # guard: incomplete_inventory
    status = cert["status"]
    require(status != "unsupported" or all(c["certified"] != {"status": "established"} for c in report["claims"]),
            "an unsupported run establishes a request")  # guard: incomplete_establishes
    require(status in ("unsupported", "inconclusive", "safe", "violation"),
            f"incomplete run with certification {status}")  # guard: incomplete_status
    engine_exit = engine.get("exit") if isinstance(engine, dict) else None
    unrun = {r: Status.NOT_CHECKED for r in requests}
    if status == "unsupported":
        return Strict(Outcome.UNSUPPORTED, None, None, unrun, str(cert["reason"])[:300], engine_exit)
    reason = cert.get("obligation") or "certified evidence over an incomplete engine run"
    return Strict(Outcome.OPEN_OBLIGATION, None, None, {r: Status.OPEN for r in requests}, str(reason)[:300], engine_exit)


def score_strict(requests: tuple[str, ...], entry: str, model: str, code: int | None, timed_out: bool,
                 stdout: bytes, wall_limit: int, pins: dict[str, str] | None = None,
                 flavor: str = "b3", *, graph: tuple[GraphFile, ...] | None = None) -> Strict:
    """The outcome of one retained strict run. Never raises: a misfit is a verifier failure."""
    if timed_out:
        return Strict(Outcome.RESOURCE_EXHAUSTED, None, None, {r: Status.OPEN for r in requests},
                      f"over {wall_limit} s")
    unrun = {r: Status.NOT_CHECKED for r in requests}
    try:
        envelope = parse(stdout)
        require(flavor in FLAVORS, f"unknown flavor {flavor}")
        expected = ENVELOPE
        if flavor == "b3" and code == 15 and envelope.get("error") == NESTED:
            expected = ENVELOPE | {"order"}
        fields = set(envelope) - ({"claim"} if flavor == "b3" else set())
        require(fields == expected, f"envelope fields differ: {sorted(fields ^ expected)}")
        require(type(envelope["exit"]) is int and envelope["exit"] == code and code in VERDICTS
                and envelope["verdict"] == VERDICTS[code], "exit and verdict disagree")  # guard: exit_verdict
        require(isinstance(envelope["files"], list), "files is not a list")
        if code in ENGINE_EXIT:
            return certified(envelope, code, requests, entry, model, pins or {}, flavor)
        if code == 15 and envelope["evidence"] is not None:
            return incomplete(envelope, requests, entry, model, pins or {}, flavor)
        return refused(envelope, code, requests, entry, model, flavor, graph)
    except (Contract, KeyError, TypeError, AttributeError) as error:
        return Strict(Outcome.VERIFIER_FAILURE, None, None, unrun, f"report contract, exit {code}: {error}"[:300])
