"""Offline declaration-only checks for run.collect captures of trace_controls.spock.

These fixed test expectations never enter the checker. The matrix still owns
run provenance and validate.observation. No decoder execution is evidenced.
"""
from collections.abc import Mapping
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
import re
from typing import Literal

from cases import BIN
from inventory import require

ENTRY = "ci/language_pairs/last/trace_controls.spock"
SOURCE = "2351b39e028c2d284b23753eb7f8673f518654ff1132ae4dfc3c02647263f067"
STATEMENT = "SourceStatementV11.Claim"
PROFILE = ["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"]
Setting = Literal["setting.hidden", "setting.inputs", "setting.environment", "setting.log"]
Names = tuple[str, ...]


@dataclass(frozen=True)
class DeclarationResult:
    setting: Setting
    requests: tuple[tuple[str, str], ...]
    evidence: Literal["declaration only"] = field(default="declaration only", init=False)


@dataclass(frozen=True)
class Control:
    setting: Setting
    good: str
    bad: str | None = None
    hidden: Names | None = None
    inputs: Names | None = None
    environment: Names | None = None
    log: Names | None = None

    def owner(self, action: str) -> str:
        if action in (self.hidden or ()):
            return "environment" if self.environment is None or action in self.environment else "system"
        return "test" if self.inputs is None or action in self.inputs else "system"

    def trace(self) -> dict:
        # The fixture inherits four base settings. Overrides retain their slot.
        position = 4
        trace = {}
        for key, names in (("hidden", self.hidden), ("inputs", self.inputs),
                           ("environment", self.environment), ("log", self.log)):
            trace[key] = None if names is None else dict(position=position, names=list(names))
            if names is not None:
                position += 1
        owners = [["State::" + name, self.owner(name)] for name in ("send", "reset", "line")]
        return dict(trace, owners=owners, evidence="declaration only")


# PAIRS and ORDERED from last/trace_controls.py. Importing the live probe
# would load the corpus judge, which deliberately refuses optimized Python.
CONTROLS = (
    Control("setting.hidden", "hidden_ok", "hidden_bad", hidden=("send",)),
    Control("setting.inputs", "inputs_ok", "inputs_bad", inputs=("send",)),
    Control("setting.inputs", "inputs_none", "inputs_none_bad", inputs=()),
    Control("setting.inputs", "ordered_inputs", inputs=("reset", "send")),
    Control("setting.environment", "environment_ok", "environment_bad",
            hidden=("send",), inputs=("reset",), environment=("send",)),
    Control("setting.environment", "environment_none", "environment_none_bad",
            hidden=("send",), inputs=("reset",), environment=()),
    Control("setting.environment", "environment_default", "environment_default_bad",
            hidden=("send",), inputs=("reset",)),
    Control("setting.environment", "ordered_environment",
            hidden=("send", "reset"), inputs=(), environment=("reset", "send")),
    Control("setting.log", "log_ok", "log_bad", log=("line",)),
    Control("setting.log", "decoder_swap", "decoder_violation", log=("reverse",)),
)


def _exact(actual: object, expected: object, message: str) -> None:
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def _validate(case: dict, model: str, trace: dict, bad: bool) -> str:
    require(case["command"] == [BIN, "check", ENTRY, "--model", model]
            and case["files"] == {ENTRY: SOURCE} and case["lowered"] == [None, None],
            f"{model}: wrong source or lowering")
    code, stock = case["stock"]
    outcome = dict(kind="invariant", name="State::small") if bad else dict(kind="ok")
    _exact([code, stock["outcome"], stock["unchecked"], stock.get("back_to")],
           [int(bad), outcome, [], None], f"{model}: wrong ordinary outcome")
    steps = stock["trace"]
    require(isinstance(steps, list), f"{model}: missing ordinary trace")
    require(len(steps) == (2 if bad else 0), f"{model}: wrong ordinary trace length")
    if bad:
        _exact(steps[0], dict(action=None, args=[], state=dict(n=0)),
               f"{model}: wrong initial action, arguments or state")
        _exact(steps[1], dict(action="State::send", args=[], state=dict(n=2)),
               f"{model}: wrong failing action, arguments or state")

    # The attempt log binds the request independently of the answer.
    attempts = case["attempts"]
    require(isinstance(attempts, list) and attempts, f"{model}: missing attempts")
    final = attempts[-1]
    request = final["request"]
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request)
            and request != "0" * 64
            and all(a["model"] == model and a["request"] == request for a in attempts),
            f"{model}: wrong request")
    status = "refuted" if bad else "verified-full"
    routes = ("spans", "whole") if bad else ("proposed", "whole")
    require(final["statement"] == STATEMENT and final["status"] == status and final["reason"] == "-"
            and final["route"] in routes
            and all(type(final[k]) is int and final[k] > 0 for k in ("audit", "replay")),
            f"{model}: wrong safety attempt")

    receipt = dict(request=request, statement=STATEMENT, trace=trace)
    expected = dict(status=status, semantics="v1.1", engine="finite", trace=trace, receipt=receipt)
    if trace["hidden"] is not None:
        expected["hidden"] = trace["hidden"]
    if bad:
        expected.update(states=2, failure=dict(predicateFalse=dict(slot=0)),
                        scope=dict(constraints=[], omitted=[], pending=[]))
    elif final["route"] == "proposed":
        expected["engine"] = "induction"
        receipt["invariants"] = "proposed"
    record = dict(model=model, profile=PROFILE, unsigned=True, experimental=True, result=expected)
    _exact(case["answer"], [int(bad), record], f"{model}: wrong safety answer or declaration")
    return request


def validate_declarations(cases: Mapping[str, dict]) -> tuple[DeclarationResult, ...]:
    """Require all eight safety pairs and both ordering controls before reporting."""
    try:
        require(sha256(Path(ENTRY).read_bytes()).hexdigest() == SOURCE, "trace fixture drift")
        groups: dict[Setting, list[tuple[str, str]]] = {}
        seen: set[str] = set()
        for control in CONTROLS:
            for model in (control.good, control.bad):
                if model is None:
                    continue
                request = _validate(cases[model], model, control.trace(), model == control.bad)
                require(request not in seen, f"{model}: reused request")
                seen.add(request)
                groups.setdefault(control.setting, []).append((model, request))
        require(len(cases) == len(seen), "unexpected declaration case")
        return tuple(DeclarationResult(key, tuple(rows)) for key, rows in groups.items())
    except (KeyError, IndexError, AttributeError, TypeError, OSError) as error:
        raise ValueError("malformed declaration evidence or missing source") from error
