"""Bind a proposed answer to the original module graph and the selected proof."""
from __future__ import annotations

import json
from pathlib import Path
import re

from run import Lane


def prove(runner: Lane, directory: Path, model: str, proposal: str) -> str:
    label, *lines = proposal.splitlines()
    route = label.removeprefix("linked ")
    if not lines or (route in ("progress", "fair") and len(lines) != 1):
        raise SystemExit("wrong number of imported answers")
    places, answers = [], []
    for line in lines:
        match = re.fullmatch(r"([0-9]+) ([0-9]+) (true|false)", line)
        if not match:
            raise SystemExit(f"unexpected answer {line!r}")
        p, i, b = match.groups()
        places.append(f"⟨{p}, {i}⟩")
        answers.append(b)

    name = json.dumps(model, ensure_ascii=False)
    coverage = "BranchInduct.covers"
    reader = "readW"
    if route in ("choices", "orders", "boundary"):
        if "false" in answers:
            raise SystemExit("a positive proof cannot certify a failure")
        if route == "choices":
            namespace = "LocalChoices"
        elif route == "orders":
            namespace, coverage = "Orders", "RecordSteps.covers"
        else:
            namespace, coverage = "Boundary", "Boundary.covers"
        checks = f"""def places : List Occurrence := [{", ".join(places)}]
theorem accepted : {namespace}.checkSource graph {name} = some places := kernel_rfl%"""
        statement = f"∃ scope, SafeW graph {name} scope [] [] places"
        rule = f"{namespace}.certified"
    elif route == "exclusion":
        rows = ", ".join(f"({k}, {b})" for k, b in zip(places, answers, strict=True))
        checks = f"""def places : List (Occurrence × Bool) := [{rows}]
theorem accepted : Exclusion.results graph {name} = some places := kernel_rfl%"""
        statement = f"""∀ k b, (k, b) ∈ places → if b then ∃ scope, SafeW graph {name} scope [] [] [k]
    else ∃ scope v, ViolationW graph {name} scope k (.start v)"""
        rule = "Exclusion.certified"
    elif route == "progress":
        pair = f"({places[0]}, {answers[0]})"
        checks = f"theorem accepted : BranchRegion.decideSource graph {name} = some {pair} := kernel_rfl%"
        if answers[0] == "true":
            statement = f"∃ scope, SafeW graph {name} scope [] [] [{places[0]}]"
        else:
            statement = f"∃ scope v, ViolationW graph {name} scope {places[0]} (.start v)"
        rule = "BranchRegion.certified"
    elif route == "fair":
        reader = "FairReach.readQuestion"
        checks = f"""def proposed : FairReach.Question × FairReach.Evidence := linkedFair% "source.json" {name}
theorem question : FairReach.readQuestion graph {name} = some proposed.1 := kernel_rfl%
theorem accepted : FairReach.accepts proposed.1 proposed.2 = true := kernel_rfl%"""
        statement = f"FairReach.Claim graph {name} {places[0]} {answers[0]}"
        rule = "FairReach.proved"
    else:
        raise SystemExit(f"unknown import strategy {label!r}")

    proof = rule + (" question" if route == "fair" else "") + " accepted"
    runner.compile(directory, "Result", f"""import ImportProposal
import CanonicalQuote
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
def source : Surface.Graph := inputGraph% "source.json"
def graph : Surface.Graph := (BranchImports.lower source {name}).toOption.getD source
theorem linked : BranchImports.lower source {name} = .ok graph := kernel_rfl%
{checks}
theorem result : BranchImports.Via source {name} (fun graph => {statement}) :=
  ⟨graph, linked, {proof}⟩
""")
    runner.audit(directory, "BranchImports.Via", "BranchImports.lower", reader, rule, coverage=coverage)
    return " ".join(answers)
