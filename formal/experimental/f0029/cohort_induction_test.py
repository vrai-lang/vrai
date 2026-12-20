"""Process and accounting controls only. No model receives proof credit here."""

from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from cohort_induction import assess, capped, invoke, measure, tally
from cohort_test import refusal_round
from driver import require
from driver_cases import check
from driver_transport import cases as transport


def controls(installation: Path, root: Path) -> None:
    for why in ["initial frontier exceeds 1024 states", "more than 1024 states"]:
        row = dict(strategy="finite", status="inconclusive", reason=why, exit=15)
        require(capped(row), "lost a capped result")
        for change in [dict(status="unsupported"), dict(exit=150), dict(strategy="inductive"),
                       dict(reason="more than 1 states"), dict(reason=why + " extra")]:
            require(not capped({**row, **change}), f"admitted {change}")
    transport(installation, root)
    (root / "proof-only" / "case").write_text("normal")
    cli, source = root / "spock", root / "sample.spock"
    first = check(cli, source, "one_proc", 0)
    surface = json.loads(subprocess.check_output(
        [root / "proof-only" / "surface_ast_dump", source.name], cwd=root,
        env=dict(os.environ, VRAI_CAPTURE="1")))
    metrics = invoke(cli, source, "one_proc", root / "01")
    require(metrics["exit"] == 0 and metrics["peak_bytes"] > 0 and metrics["wall_seconds"] > 0,
            "missing process measurements")
    stdout = (root / "01.stdout").read_bytes()
    require(assess(first, surface, stdout, 0)["status"] == "safe", "lost intact induction")
    for case in ("coverage", "phase", "receipt", "subject", "identity", "surface", "extra", "metrics"):
        r, graph = json.loads(stdout), deepcopy(surface)
        if case == "coverage":
            r["evidence"]["conclusion"]["covered"] = []
        elif case == "phase":
            del r["verification"][2]
        elif case == "receipt":
            r["evidence"]["receipt"] = "0" * 64
        elif case == "subject":
            r["artifact"]["subject"]["invariants"] = []
        elif case == "identity":
            r["evidence"]["identity"]["graph"] = "0" * 64
        elif case == "surface":
            graph["models"].reverse()
        elif case == "extra":
            r["artifact"]["subject"]["inductive"] = [["State", "extra"]]
        else:
            r["verification"][0]["peak_bytes"] = -1
        try:
            assess(first, graph, json.dumps(r).encode(), 0)
        except ValueError:
            continue
        raise ValueError(f"credited {case}")
    (root / "proof-only" / "case").write_text("open")
    pending = check(cli, source, "one_proc", 15, strategy="inductive")
    row = assess(first, surface, json.dumps(pending).encode(), 15)
    require(row["status"] == "inconclusive" and "InductionSafety" in row["reason"],
            "lost open obligation")
    info = dict(automatic=dict(automated=17, attempts=42), eligible=[7, 19])
    inputs = [dict(index=7, status="safe", **metrics), dict(index=19, **row, **metrics)]
    summary = tally(info, inputs)
    require(summary["combined_automated"] == 18 and summary["incremental"] == 1
            and summary["certified"] == [7] and summary["open_obligations"] == {19: row["reason"]},
            "counted an open obligation as a verdict")
    for invalid in (inputs[1:], inputs + inputs, inputs[::-1]):
        try:
            tally(info, invalid)
        except ValueError:
            continue
        raise ValueError("accepted a missing, duplicated or reordered attempt")
    refusal_round(root)
    capture = root / "transport-only"
    original = {p: p.read_bytes() for p in capture.iterdir()}
    try:
        measure(root, root / "damaged-baseline", root / "corrupt")
    except ValueError as exc:
        require("inconsistent baseline" in str(exc), f"unexpected baseline failure {exc}")
    else:
        raise ValueError("accepted a damaged baseline")
    trial = root / "explicit"
    totals = measure(root, capture, trial)
    require(totals["attempts"] == totals["outcomes"]["inconclusive"] == 7
            and totals["combined_automated"] == totals["infrastructure"] == 0,
            "lost mandatory-only cases or credited an incomplete attempt")
    require(measure(root, capture, root / "again", trial) == totals, "unstable measurement")
    case = next(trial.glob("*.stdout"))
    case.write_bytes(case.read_bytes() + b" ")
    changed = measure(root, capture, root / "damaged", trial)
    require(changed["outcomes"]["invalid_report"] == changed["infrastructure"] == 1
            and changed["combined_automated"] == 0, "lost capture corruption")
    require(original == {p: p.read_bytes() for p in capture.iterdir()}, "modified baseline")
    print("induction accounting controls passed, disposable transport only")


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as tmp:
        controls(Path(sys.argv[1]).resolve(), Path(tmp))
