"""Exercise the experimental kernel on an unset atom type, without --vary."""
from __future__ import annotations

import json
import re
import subprocess
from typing import TYPE_CHECKING

from prove_cases import ROOT, need

if TYPE_CHECKING:
    from exercise import Exercise


SOURCE = ROOT / "ci/language_pairs/last/abstract.spock"
DUTIES = ["fault freedom", "State::fits"]
ADD_FAILURE = (
    "symbolic-preservation: a set update may exceed the bound or leave no step, "
    "cutoff-enumeration: abstract_bad is not proved for every Seat: "
    "the invariants are not preserved by a step that involves 2 atoms. "
    "The one-worker views do not suffice with 2 atoms"
)


def check_receipt(model: str, row: dict) -> None:
    need(row["model"] == model and row["backend"] == "kernel", row)
    need(row["corpus_credit"] is False and row["unsigned"] is True and row["experimental"] is True, row)
    need(re.fullmatch(r"[0-9a-f]{64}", row["request"]) is not None, row)
    need(row["scope"] == "every" and row["fixed"] == {}, row)
    need(row["varying"] == [{"name": "Seat", "kind": "type", "domain": "1.."}], row)
    need(row["constraints"] == row["assumptions"] == row["omissions"] == [], row)
    need(row["requested"] == DUTIES, row)
    if model == "abstract_ok":
        need(row["status"] == "proved" and row["proved_scope"] == "every", row)
        need(row["checked"] == DUTIES and row["method"] == "cutoff-enumeration", row)
        need(row["result"]["detail"] == "cutoff-enumeration (bound=3)", row)
        need(row["result"]["witness"] is None, row)
    else:
        # Failure of preservation leaves the family open. It supplies no checked trace.
        need(row["status"] == "incomplete" and row["proved_scope"] is None, row)
        need(row["checked"] == [] and row["method"] == "none", row)
        need(row["result"] == {"reason": ADD_FAILURE}, row)


def receipt_controls(model: str, row: dict) -> None:
    check_receipt(model, row)
    axis, = row["varying"]
    changes = [
        dict(fixed={"Seat": "2"}),
        dict(varying=[dict(axis, anchor="2")]),
        dict(varying=[dict(axis, domain="1..=2")]),
        dict(scope="range"),
    ]
    if model == "abstract_ok":
        changes.extend([dict(checked=["fault freedom"]), dict(omissions=["invariants@3"])])
    else:
        changes.extend([dict(result={"reason": "engine refused: model abstract_bad needs atoms for Seat"}),
                        dict(status="proved", proved_scope="every", checked=DUTIES)])
    for change in changes:
        try:
            check_receipt(model, {**row, **change})
        except SystemExit:
            continue
        raise AssertionError(("accepted changed Seat receipt", model, change))


def abstract_seat(exercise: Exercise) -> None:
    before = SOURCE.read_bytes()
    for model, code in (("abstract_ok", 0), ("abstract_bad", 15)):
        args = [exercise.binary, "prove", SOURCE, "--local", "--json", "--model", model, "--backend", "kernel"]
        out = subprocess.run(args, capture_output=True, text=True)
        need(SOURCE.read_bytes() == before, SOURCE)
        need(out.returncode == code, (args, out.returncode, out.stdout, out.stderr))
        row = json.loads(out.stdout)
        print(json.dumps(row), flush=True)
        receipt_controls(model, row)
