"""Statement audit of the F0029 public endpoints (#577).

Each case rebuilds the leaves the installed driver runs for one strategy,
in a fresh work directory, then audits the leaf endpoints against the
reviewed ledger in StatementAuditLedger.lean. The controls module runs
first and must reject every weakened endpoint.
"""

import json
import re
import runpy
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPECS = HERE.parents[2] / "spock" / "specs"
LEAN_VERSION = "v4.37.0"


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    model: str
    leaves: list[str]
    generator: str | None = None
    family: str = ""
    limit: int | None = None
    constraint: str | None = None
    endpoints: list[str] = field(default_factory=list)
    summaries: list[str] = field(default_factory=list)
    # Library endpoints need no fixture. Audit them in the named module.
    library: str | None = None


FINITE = ["F0029.Finite.Run.verified", "F0029.Finite.certify"]
INDUCTIVE = ["InductionSelect", "InductionInput", "InductionBase", "InductionSafety",
             "InductionAdvance", "DriverResult"]
PARAMETRIC = ["InductionSelect", "ParametricInput", "ParametricBase", "ParametricStep",
              "DriverUniversal"]
INDUCTION = ["F0029.Induction.Run.certified", "F0029.Induction.Run.transfer",
             "F0029.Driver.projectResult", "F0029.Induction.conclude"]

CASES = [
    Case("elaboration", "", "", [], library="Extension",
         endpoints=["F0029.endToEnd", "F0029.Assignment.endToEnd"]),
    Case("finite_closure", "lost_update.spock", "one_proc", ["FiniteVerify"], "DriverGenerate",
         limit=1024, endpoints=FINITE, summaries=["F0029.Finite.Run.summary"]),
    Case("finite_failure", "lost_update.spock", "two_procs", ["FiniteVerify"], "DriverGenerate",
         limit=1024, endpoints=FINITE, summaries=["F0029.Finite.Run.summary"]),
    Case("filtered_closure", "lost_update.spock", "one_proc", ["FilteredVerify"],
         "FilteredGenerate", limit=1024, constraint="self.x == 0",
         endpoints=["F0029.Finite.Filtered.Run.verified", "F0029.Finite.Filtered.certifyFiltered"],
         summaries=["F0029.Finite.Filtered.Run.summary"]),
    Case("fixed_induction", "key_value_store.spock", "small", INDUCTIVE,
         endpoints=INDUCTION + ["F0029.Induction.Run.verdict"],
         summaries=["F0029.Induction.Run.summary"]),
    Case("parametric", "tcommit.spock", "three_rms", PARAMETRIC, family="RM",
         endpoints=INDUCTION + ["F0029.Induction.Run.everySize", "F0029.Induction.Run.anchor",
                                "F0029.Induction.Run.inputExact"],
         summaries=["F0029.Induction.Run.summary"]),
]


# The installed Rust search checker (#585). Each case audits the final
# endpoint the checker compiles for that packet, at its installation.
INSTALLED = [
    Case(f"rust_{model}", "", model, [], endpoints=["F0029.RustSearch.Run.verified"],
         summaries=["F0029.RustSearch.response"])
    for model in ("one_proc", "two_procs")
]
# The downstream receipt interface must accept the shipped statement as is.
RECEIPT = """
namespace F0029.RustSearch.Run
example : ∃ s, ReceiptFor capture.1 capture.2 s := verified.receipt
end F0029.RustSearch.Run
"""


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise SystemExit(f"statement audit: {reason}")


def lean_name(dotted: str) -> str:
    return "`" + dotted


def filtered_source(predicate: str) -> str:
    # The same constrained fixture as driver_cases.filtered_fixture.
    source = (SPECS / "lost_update.spock").read_text()
    return (source.replace("    fn terminated",
                           f"    fn admits(self) -> Bool {{ {predicate} }}\n\n    fn terminated")
            .replace("    deadlock = false;",
                     "    deadlock = false;\n    constraints = [State::admits];"))


class Lane:
    def __init__(self, runner: Path, modules: Path, audit: Path):
        self.runner = runner
        self.path = f"{audit}:{modules}"
        self.lean = Path.home() / f".elan/toolchains/leanprover--lean4---{LEAN_VERSION}/bin/lean"

    def run(self, work: Path, file: str, *, module: bool) -> str:
        args = [sys.executable, "-B", str(self.runner), "--lean-path", f"{work}:{self.path}",
                str(self.lean), "-j1", "-M16384", "-DwarningAsError=true"]
        if module:
            args += ["-o", str(work / file.replace(".lean", ".olean"))]
        proc = subprocess.run([*args, file], cwd=work, capture_output=True)
        out = proc.stdout.decode(errors="replace")
        if proc.returncode:
            raise SystemExit(f"{work.name}/{file} exit {proc.returncode}:\n{out[-4000:]}"
                             + proc.stderr.decode(errors="replace")[-1200:])
        status = json.loads(proc.stderr.splitlines()[-1])
        require(status["exit"] == 0 and status["stop_reason"] is None, f"guard stopped {file}")
        return out


def export(dump: Path, source: Path) -> bytes:
    proc = subprocess.run([dump, source.name], cwd=source.parent, capture_output=True,
                          env={"VRAI_CAPTURE": "1", "PATH": "/usr/bin:/bin"})
    require(proc.returncode == 0, f"export failed for {source}")
    surface = json.loads(proc.stdout)
    return json.dumps(surface, sort_keys=True, separators=(",", ":")).encode()


def audit_file(case: Case, leaf: str, strict: bool) -> str:
    endpoints = ", ".join(lean_name(e) for e in case.endpoints)
    summaries = ", ".join(lean_name(s) for s in case.summaries)
    return f"""import {leaf}
import StatementAuditLedger

open Lean Elab Command F0029.StatementAudit in
run_cmd do
  let endpoints : List Name := [{endpoints}]
  let summaries : List Name := [{summaries}]
  let lines ← liftTermElabM do
    let mut lines := #[]
    for e in endpoints do
      for l in ← inventory e do lines := lines.push s!"{{e}}\\t{{l}}"
    for s in summaries do
      for l in ← inventory s true do lines := lines.push s!"{{s}}\\t{{l}}"
    return lines
  IO.FS.writeFile "inventory.txt" ("\\n".intercalate lines.toList ++ "\\n")
  let errors ← liftTermElabM <| check endpoints summaries F0029.StatementAudit.Ledger.{case.name}
  unless errors.isEmpty || !{str(strict).lower()} do
    throwError "statement audit failed for {case.name}:\\n{{"\\n".intercalate errors.toList}}"
"""


def run_case(lane: Lane, dump: Path, out: Path, case: Case, strict: bool) -> Path:
    work = out / case.name
    work.mkdir()
    if case.library:
        (work / "Audit.lean").write_text(audit_file(case, case.library, strict))
        lane.run(work, "Audit.lean", module=False)
        return work
    if case.constraint is None:
        source = SPECS / case.source
    else:
        source = work / "filtered.spock"
        source.write_text(filtered_source(case.constraint))
    (work / "surface.json").write_bytes(export(dump, source))
    (work / "selection").write_text(case.model)
    (work / "limit").write_text(str(case.limit))
    (work / "family").write_text(case.family)
    if case.generator:
        shutil.copyfile(HERE / f"{case.generator}.lean", work / f"{case.generator}.lean")
        lane.run(work, f"{case.generator}.lean", module=False)
        require((work / "candidate.json").is_file(), f"{case.name}: no candidate")
    for leaf in case.leaves:
        template = "DriverSelect.lean" if leaf == "InductionSelect" else f"{leaf}.lean"
        shutil.copyfile(HERE / template, work / f"{leaf}.lean")
        lane.run(work, f"{leaf}.lean", module=True)
    claim = json.loads((work / "claim.json").read_text())
    require(claim["selection"] == case.model, f"{case.name}: claim selection")
    (work / "Audit.lean").write_text(audit_file(case, case.leaves[-1], strict))
    lane.run(work, "Audit.lean", module=False)
    return work


def installed_case(lane: Lane, installation: Path, runs: Path, out: Path, case: Case,
                   strict: bool) -> Path:
    """Rebuild the checker's last leaf on its own compiled packet directory."""
    work = out / case.name
    shutil.copytree(runs / case.model, work)
    require((work / "rust-run.json").is_file() and (work / "proposal.json").is_file(),
            f"{case.name}: not a checked packet directory")
    stated = (installation / "RustSearchVerify.lean").read_bytes()
    require(stated == (HERE / "RustSearchVerify.lean").read_bytes(),
            "installed RustSearchVerify.lean differs from the audited source")
    after = runpy.run_path(str(installation / "rust_search_check.py"))["AFTER"]
    (work / "RustSearchVerify.lean").write_text("import RustSearchReadiness\n" + stated.decode()
                                                + after)
    lane.run(work, "RustSearchVerify.lean", module=True)
    require((work / "verified.json").read_bytes() == (work / "proposal.json").read_bytes(),
            f"{case.name}: verified and proposed results disagree")
    shutil.copyfile(HERE / "RustSearchReceipt.lean", work / "RustSearchReceipt.lean")
    lane.run(work, "RustSearchReceipt.lean", module=True)
    text = audit_file(case, "RustSearchVerify", strict).replace(
        "import StatementAuditLedger\n", "import RustSearchReceipt\nimport StatementAuditLedger\n"
        + RECEIPT, 1)
    (work / "Audit.lean").write_text(text)
    lane.run(work, "Audit.lean", module=False)
    return work


def build_audit(lane: Lane, build: Path, controls: bool) -> None:
    """The audit and ledger modules, then the controls, which must pass."""
    build.mkdir()
    for module in ["StatementAudit", "StatementAuditLedger"]:
        shutil.copyfile(HERE / f"{module}.lean", build / f"{module}.lean")
        lane.run(build, f"{module}.lean", module=True)
    if controls:
        shutil.copyfile(HERE / "StatementAuditControls.lean", build / "StatementAuditControls.lean")
        log = lane.run(build, "StatementAuditControls.lean", module=False)
        require("statement audit controls rejected every weakening" in log, "controls did not run")
        print("controls rejected every weakening", flush=True)


# Who closes each generic lemma's premises, per case. The audit checks
# that the consumer is audited too and uses the lemma in its proof.
CONSUMERS = {
    "finite_closure": {"F0029.Finite.certify": "F0029.Finite.Run.verified"},
    "finite_failure": {"F0029.Finite.certify": "F0029.Finite.Run.verified"},
    "filtered_closure": {
        "F0029.Finite.Filtered.certifyFiltered": "F0029.Finite.Filtered.Run.verified"},
    "fixed_induction": {
        "F0029.Induction.conclude": "F0029.Induction.Run.verdict",
        "F0029.Driver.projectResult": "F0029.Induction.Run.transfer",
        "F0029.Induction.Run.transfer": "F0029.Induction.Run.certified"},
    "parametric": {
        "F0029.Induction.conclude": "F0029.Induction.Run.everySize",
        "F0029.Driver.projectResult": "F0029.Induction.Run.transfer",
        "F0029.Induction.Run.transfer": "F0029.Induction.Run.certified"},
}

INVENTORY = "driver.py:inventory"
TYPED = "each listed member is well typed"
REACH = "the guarantee quantifies over reachable states"
MEMBER = "the guarantee quantifies over each listed member"
TRACE = "conditions on the states of the reported trace"
RUST = r"^⊢>F0029\.RustSearch\.Established"
DEADLOCK = ("deadlock freedom is claimed only under the model's deadlock policy, "
            "which Agrees binds to the source semantics")
WITNESS = "a fact about the rows or trace the checker built, proved for that witness"
FILTER = "the stated meaning excludes states the model constraints reject"

# (kind, key pattern, discharge). The first match wins. A finding that
# matches no rule cannot enter the ledger, so the audit fails on it.
RULES: list[tuple[str, str, str]] = [
    ("hypothesis", r"#\d+ data ", "domain:subject data fixed by the consumer"),
    ("hypothesis", r"#1 prop LT\.lt$", "domain:the family claim covers every positive size"),
    ("hypothesis", r"^#3 prop F0029\.(Assignment\.)?Valid$",
     "domain:translation is claimed only for a well-typed input"),
    ("hypothesis", r"#\d+ prop ", "construction"),
    ("field", r"#\d+\.", "construction"),
    # The installed Rust endpoint has no hypotheses. Its conclusion opens
    # Evidence, whose constructor facts are guarantees about the rows or
    # trace the checker produced. No driver.py check runs on this path.
    ("conditional", RUST + r".*(Quiet|quiet) Eq( #\d+)?$", "semantic:" + DEADLOCK),
    ("conditional", RUST + r".*(InitOk|StepOk|IRSafe\.init|IRLocal\.steps|CoverOK\.init) Eq$",
     "semantic:" + FILTER),
    ("conditional", RUST + r".* (TypedTLA\.Reachable|Pipeline\.Lowering\.IRReach|"
     r"SourceSem\.Reachable|Pipeline\.Model\.(Init|Next))$", "semantic:" + REACH),
    ("conditional", RUST + r".* Membership\.mem( #\d+)?$", "semantic:" + MEMBER),
    ("conditional", RUST + r".*\.Pipeline\.Model\.Typed\.\w+ ", "semantic:" + TYPED),
    ("conditional", RUST + r".* Ne$", "semantic:step properties exclude stuttering steps"),
    ("conditional", RUST + r".*Explains\.", "semantic:" + TRACE),
    ("conditional", RUST + r".* stuck ", "semantic:" + WITNESS),
    # A generic lemma's result matches on its candidate. Each consumer fixes
    # the candidate, so the match reduces there and is audited in full.
    ("conditional", r"^⊢\.F0029\.Finite\.(Filtered\.)?Certified(Filtered)?\.result>"
     r"F0029\.Finite\.(Filtered\.)?Meaning(Filtered)? stuck ", "construction"),
    ("conditional", r"\.Pipeline\.Model\.Typed\.\w+ ", "semantic:" + TYPED),
    ("conditional", r"Pipeline\.Model\.(NotDead|Quiet) Eq$", "runtime:" + INVENTORY),
    ("conditional", r"Source\.safe Eq$", "runtime:" + INVENTORY),
    ("conditional", r"Pipeline\.Model\.Quiet Eq #2$", "runtime:" + INVENTORY),
    ("conditional", r"Source\.safe Eq #2$", "runtime:" + INVENTORY),
    ("conditional", r"(Pipeline\.SafeC?|Source\.safe) TypedTLA\.Reachable$", "semantic:" + REACH),
    ("conditional", r"(Global|GlobalC|Holds|StepHolds|Source\.safe|FilteredSource\.holds) "
     r"Membership\.mem( #\d+)?$", "semantic:" + MEMBER),
    ("conditional", r"Explains\.", "semantic:" + TRACE),
    ("conditional", r"(FilteredSource\.valid|InitOk|StepOk) Eq( #\d+)?$", "runtime:" + INVENTORY),
    ("conditional", r"(GlobalC|LocalC) Pipeline\.Model\.(Init|Next)$", "semantic:" + REACH),
    ("conditional", r"FilteredSource\.safe F0029\.Machine\.Source\.(starts|follows)$",
     "semantic:" + REACH),
    ("conditional", r"StepOk Ne$", "semantic:step properties exclude stuttering steps"),
    ("decidable", r".", "kernel"),
]


def classify(case: str, endpoint: str, kind: str, key: str) -> str | None:
    for rule_kind, pattern, discharge in RULES:
        if rule_kind == kind and re.search(pattern, key):
            if discharge == "construction":
                consumer = CONSUMERS.get(case, {}).get(endpoint)
                return None if consumer is None else f".construction `{consumer}"
            tag, _, why = discharge.partition(":")
            return f".{tag}" + (f" {json.dumps(why)}" if why else "")
    return None


def write_ledger(runs: list[Path]) -> None:
    """Regenerate the ledger from inventory runs. Review the diff."""
    lines = []
    missing = []
    for case in CASES + INSTALLED:
        lines.append(f"def {case.name} : List Entry := [")
        found = [run / case.name / "inventory.txt" for run in runs
                 if (run / case.name / "inventory.txt").is_file()]
        require(len(found) == 1, f"{case.name}: need exactly one inventory")
        rows = found[0].read_text().splitlines()
        for row in rows:
            endpoint, kind, key, digest, _ = row.split("\t", 4)
            discharge = classify(case.name, endpoint, kind, key)
            if discharge is None:
                missing.append(f"{case.name}: {endpoint} {kind} {key}")
                continue
            lines.append(f"  ⟨`{endpoint}, .{kind}, {json.dumps(key, ensure_ascii=False)}, "
                         f"\"{digest}\", {discharge}⟩,")
        if lines[-1].endswith(","):
            lines[-1] = lines[-1][:-1]
        lines.append("]\n")
    require(not missing, "unclassified findings:\n" + "\n".join(missing))
    path = HERE / "StatementAuditLedger.lean"
    text = path.read_text()
    head = text.split("-- generated\n", 1)[0]
    path.write_text(head + "-- generated\n" + "\n".join(lines) + "end F0029.StatementAudit.Ledger\n")


RUNTIME = re.compile(r'\.runtime "driver\.py:([a-z_]+)"')


def check_runtime_names() -> None:
    """Every runtime discharge names a function the installed driver defines."""
    ledger = (HERE / "StatementAuditLedger.lean").read_text()
    driver = (HERE / "driver.py").read_text()
    names = set(RUNTIME.findall(ledger))
    require(bool(names), "ledger names no runtime check")
    for name in sorted(names):
        require(re.search(rf"^def {name}\(", driver, re.M) is not None,
                f"runtime check driver.py:{name} does not exist")


def main() -> None:
    if sys.argv[1] == "--ledger":
        write_ledger([Path(a) for a in sys.argv[2:]])
        return
    if sys.argv[1] == "--installed":
        strict = sys.argv[2] != "--inventory"
        runner, installation, runs, out = (Path(a) for a in sys.argv[2 if strict else 3:])
        require(runner.name == "lane_lean.py" and (installation / "manifest.json").is_file()
                and runs.is_dir(), "arguments")
        require(not out.exists(), f"{out} exists")
        out.mkdir(parents=True)
        lane = Lane(runner, installation / "modules", out / "audit")
        build_audit(lane, out / "audit", False)
        for case in INSTALLED:
            work = installed_case(lane, installation, runs, out, case, strict)
            print(case.name, "audited", sum(1 for _ in (work / "inventory.txt").open()),
                  "findings", flush=True)
        return
    strict = sys.argv[1] != "--inventory"
    args = sys.argv[1 if strict else 2:]
    runner, modules, dump, out = (Path(a) for a in args[:4])
    only = args[4:]
    require(runner.name == "lane_lean.py" and modules.is_dir() and dump.is_file(), "arguments")
    require(not out.exists(), f"{out} exists")
    out.mkdir(parents=True)
    lane = Lane(runner, modules, out / "audit")
    build_audit(lane, out / "audit", strict)
    for case in CASES:
        if only and case.name not in only:
            continue
        work = run_case(lane, dump, out, case, strict)
        print(case.name, "audited", sum(1 for _ in (work / "inventory.txt").open()), "findings",
              flush=True)
    if strict:
        check_runtime_names()


if __name__ == "__main__":
    main()
