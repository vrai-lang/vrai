"""Experimental replay of omitted properties. No receipt, promotion or corpus credit."""
from collections.abc import Callable
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
TWO = HERE.parent / "v11_twostate"
parts = runpy.run_path(str(TWO / "parts.py"))["parts"]


def place(key: str) -> str:
    """Only canonical occurrence numbers from the proposal may enter Lean syntax."""
    if not re.fullmatch(r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", key):
        raise ValueError("invalid property occurrence")
    return "⟨" + key.replace(".", ", ") + "⟩"


def replay(family: bool, properties: dict) -> dict[str, str]:
    """Rebind the roots in a separate module, using fresh graph and model literals."""
    modules: dict[str, str] = {}

    def module(name: str, imports: list[str], lines: list[str]) -> None:
        modules[name] = "\n".join([*(f"import {dep}" for dep in imports), "open F0.V11", "namespace Review",
                                   "set_option Elab.async false", "set_option maxRecDepth 65536",
                                   *lines, "end Review", ""])

    data = ['def source : Surface.Graph := inputGraph% "graph.json"', 'def model : String := modelName%']
    if family:
        data += ["def c : TwoContext := twoContext% family",
                 "theorem bound : readFamilyTwo source model = .ok c := kernel_rfl%"]
    else:
        data += ["def c : TwoContext := twoContext% ordinary",
                 "theorem bound : BoundTwo source model c.base.scope c := ⟨kernel_rfl%, rfl⟩"]
    proof: list[str] = []
    audit = ["import TwoCheck", "import Release", "open F0.V11 F0029.B0.V1.Inventory",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 24000000"]

    def root(name: str, target: str, term: str, positive: bool) -> None:
        proof.append(f"theorem {name} : {target} := {term}")
        needs = ["readFamilyTwo" if family else "readTwo"]
        if not family:
            needs += ["TwoStatementV11.claim", "TwoStatementV11.describes", "pairing"]
            if positive:
                needs += ["safeR", "safeS", "closed_safe", "holdsTwo"]
        if positive:
            needs += ["provesTwo_sound", "TwoContext.sat_parts", "closes_sound"]
        else:
            needs += ["brokenTwo_sound", "TwoContext.refutes_sound"]
        names = ", ".join("``" + n for n in needs)
        audit.extend([f"example : {target} := Review.{name}",
                      "run_cmd do",
                      f"  let root := ``Review.{name}",
                      "  for (m, _) in ← imports (← Lean.getEnv) root do",
                      "    if m == `TwoSelect || m == `V11TwoSearch then throwError \"search imported\"",
                      f"  Release.audit root [{names}] []"])

    holds = [key for key, item in properties.items() if "proofs" in item]
    if holds:
        data += ['def all : Tree := tree% "two-cert.json"',
                 'theorem starts : c.base.starts.all all.has = true := kernel_rfl%',
                 'theorem body : clean c.base all all = true := kernel_rfl%']
    module("TwoBasis", ["TwoReview"], data)
    source = '(inputGraph% "graph.json") modelName%'
    older = ("TwoReview.base bound kernel_rfl% starts body "
             "(show Tree.every _ _ = true from kernel_rfl%) kernel_rfl% "
             "(show Tree.every _ _ = true from kernel_rfl%)")
    for i, key in enumerate(holds):
        at = place(key)
        # Share the context and proof literals. Each conjunct gets a kernel
        # reduction on its own, and the conclusion still checks the suffix.
        setup, checks, conclusion = parts(at, f'proofs% "two-cert.json" "{key}"', len(properties[key]["proofs"]))
        begin, end = f"namespace Q{i}", f"end Q{i}"
        module(f"TwoQuestion{i}", ["TwoBasis"], [begin, setup, end])
        for j, check in enumerate(checks):
            module(f"TwoPart{i}_{j}", [f"TwoQuestion{i}"], [begin, check, end])
        proof.extend([begin, conclusion, end])
        if family:
            root(f"holds{i}", f"FamilyTwoHolds {source} {at}",
                 f"⟨c, bound, provesTwo_sound (reached_mem starts body) Q{i}.checked⟩", True)
        else:
            older = f"holdsTwo bound ({older}) starts body Q{i}.checked"
    if holds and not family:
        places = ", ".join(map(place, reversed(holds)))
        root("proved", f"twoClaim% (.holds [] [{places}])",
             f"TwoStatementV11.claim (coverage := c.base.scope) kernel_rfl% ({older})", True)
    for i, (key, item) in enumerate(properties.items()):
        if "lasso" in item:
            witness = f'{place(key)} (lasso% "two-cert.json" "{key}")'
            if family:
                root(f"broken{i}", f"FamilyTwoRefuted {source} {witness}",
                     "⟨c, bound, brokenTwo_sound kernel_rfl%⟩", False)
            else:
                root(f"broken{i}", f"twoClaim% (.refuted {witness})",
                     "TwoStatementV11.claim (coverage := c.base.scope) kernel_rfl% "
                     "(violationTwo bound kernel_rfl%)", False)
    module("TwoCheck", list(modules), proof)
    modules["TwoAudit"] = "\n".join(audit) + "\n"
    return modules


def review(job: Path, compile_one: Callable[[str], None]) -> dict:
    """Use the command's limits for search and replay. Never import search into the proof."""
    for name in ("V11Two", "V11TwoFamily", "V11TwoCert", "V11TwoQuote", "V11TwoSearch"):
        (job / (name + ".lean")).write_bytes((TWO / (name + ".lean")).read_bytes())
        compile_one(name)
    for src in (HERE.parent / "statement_v11" / "TwoStatementV11.lean", HERE / "TwoReview.lean", HERE / "TwoSelect.lean"):
        (job / src.name).write_bytes(src.read_bytes())
        compile_one(src.stem)
    if not (job / "two.json").exists():
        return dict(checked={}, reason="no matching property")
    family, slots = json.loads((job / "two.json").read_bytes())
    reader = "readFamilyTwo" if family else "readTwo"
    cert = job / "two-cert.json"
    if not cert.exists():
        return dict(reader=reader, checked={}, unreviewed=slots)
    evidence = cert.read_bytes()
    properties = json.loads(evidence)["properties"]
    if not properties.keys() <= set(slots) or any(set(p) not in ({"proofs"}, {"lasso"}) for p in properties.values()):
        raise ValueError("unexpected evidence")
    if properties:
        for name, text in replay(family, properties).items():
            (job / (name + ".lean")).write_text(text)
            compile_one(name)
        if evidence != cert.read_bytes():
            raise ValueError("evidence drift")
    checked = {k: "holds" if "proofs" in item else "refuted" for k, item in properties.items()}
    return dict(reader=reader, checked=checked, unreviewed=[k for k in slots if k not in checked])
