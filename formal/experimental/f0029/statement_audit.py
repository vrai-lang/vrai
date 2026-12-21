"""Statement audit of the F0029 public endpoints (#577).

Each case rebuilds the leaves the installed driver runs for one strategy,
in a fresh work directory, then audits the leaf endpoints against the
reviewed ledger in StatementAuditLedger.lean and the reviewed module
allowlist in StatementAllowlist.lean. The controls module runs first and
must reject every weakened endpoint.

Declared gaps. The audit covers statements, not these:
- Input binding. `rustCapture%` and the driver's quotations build the
  subject through compiled JSON parsing, decoding and ToExpr. No kernel
  statement ties `capture.1` to the packet bytes; `verify_sound` exists
  but is not applied to the literal.
- Rendering. claim.json and verified.json come from compiled evaluation
  of a summary on the theorem's own subject. The audit only shows that
  the summary's closure has no non-core opaque or compiled-only constant.
- The #520 wiring.
- Proofs inside definitions. The allowlist walks a definition's value
  whole, including the types of proofs inside it. checkLowering builds
  the simulation context Lowering.Cx, whose proof field is stated with
  the proof-side VT and IInc, so the Rust policy lists Lowering.Sim and
  Lowering.Back. Certificate273's closure check reaches the Cert modules,
  so the policy admits LeslieSim's LiveOracle, LCert, Spec, FairSpec,
  Level, action, enabled, segCheck and allIdx too: 46 VT, IInc and
  LeslieSim declarations in all, counting matcher and recursion
  auxiliaries. The summaries, which are compiled rendering, are not
  walked.
- Splice tagging. The spliced names are read from the work directory's
  source with a pattern. Lean requires each to be an existing definition
  of data, but a match on some other data definition would still drop its
  value from the digests. Tagging by the elaborator needs the installed
  modules.
- The Rust reference pins one level: `Established capture.1 capture.2`.
  What Established means is pinned by the closure hash and the allowlist,
  not by a hand-written reference.
- Proposal-only leaves are checked lexically: their source names neither
  claim.json nor verified.json, and no verify phase names the leaf.
- Props inside data. A closed atom hides a direct Prop argument or a user
  or anonymous instance, but not a Prop nested in data, such as
  `[a → b] = [True]`. No shipped endpoint has one; the reference
  statements are what pin such a shape.
"""

import hashlib
import json
import re
import runpy
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from driver import encode
from driver_cases import family_path
from induction_control import parametric_control
from record_family_cases import fixtures as record_fixtures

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
    # A source built by the driver's own fixture code: "mutant" or "prepared".
    fixture: str | None = None
    # The driver's record templates stand in for ParametricBase and Step.
    record: bool = False
    # Replay a family trace at a fixed size (DriverReplay).
    replay: bool = False
    # The reviewed module allowlist in StatementAllowlist.lean.
    allowlist: str = ""


FINITE = ["F0029.Finite.Run.verified", "F0029.Finite.certify"]
INDUCTIVE = ["InductionSelect", "InductionInput", "InductionBase", "InductionSafety",
             "InductionAdvance", "DriverResult"]
PARAMETRIC = ["InductionSelect", "ParametricInput", "ParametricBase", "ParametricStep",
              "DriverUniversal"]
INDUCTION = ["F0029.Induction.Run.certified", "F0029.Induction.Run.transfer",
             "F0029.Driver.projectResult", "F0029.Induction.conclude"]

CASES = [
    Case("elaboration", "", "", [], library="Extension",
         endpoints=["F0029.endToEnd", "F0029.Assignment.endToEnd"], allowlist="elaboration"),
    Case("finite_closure", "lost_update.spock", "one_proc", ["FiniteVerify"], "DriverGenerate",
         limit=1024, endpoints=FINITE, summaries=["F0029.Finite.Run.summary"],
         allowlist="finite"),
    Case("finite_failure", "lost_update.spock", "two_procs", ["FiniteVerify"], "DriverGenerate",
         limit=1024, endpoints=FINITE, summaries=["F0029.Finite.Run.summary"],
         allowlist="finite"),
    Case("filtered_closure", "lost_update.spock", "one_proc", ["FilteredVerify"],
         "FilteredGenerate", limit=1024, constraint="self.x == 0",
         endpoints=["F0029.Finite.Filtered.Run.verified", "F0029.Finite.Filtered.certifyFiltered"],
         summaries=["F0029.Finite.Filtered.Run.summary"], allowlist="filtered"),
    Case("fixed_induction", "key_value_store.spock", "small", INDUCTIVE,
         endpoints=INDUCTION + ["F0029.Induction.Run.verdict"],
         summaries=["F0029.Induction.Run.summary"], allowlist="fixedInduction"),
    Case("parametric", "tcommit.spock", "three_rms", PARAMETRIC, family="RM",
         endpoints=INDUCTION + ["F0029.Induction.Run.everySize", "F0029.Induction.Run.anchor",
                                "F0029.Induction.Run.inputExact"],
         summaries=["F0029.Induction.Run.summary"], allowlist="parametric"),
    # Deadlock is mandatory here, so the driver installs the record templates.
    Case("record", "", "three_rms", PARAMETRIC, family="RM", fixture="prepared", record=True,
         endpoints=INDUCTION + ["F0029.Induction.Run.everySize", "F0029.Induction.Run.anchor",
                                "F0029.Induction.Run.inputExact"],
         summaries=["F0029.Induction.Run.summary"], allowlist="parametric"),
    Case("replay", "", "three_rms", ["InductionSelect", "ParametricInput", "DriverReplay"],
         family="RM", fixture="mutant", replay=True,
         endpoints=["F0029.Induction.Run.verified", "F0029.Induction.Run.inputExact"],
         summaries=["F0029.Induction.Run.familyClaim"], allowlist="replay"),
]

# Installed leaves that issue no claim. Each one only proposes or diagnoses.
PROPOSAL_ONLY = {
    "DriverGenerate": "finite proposal",
    "FilteredGenerate": "filtered finite proposal",
    "DriverProbe": "parametric proposal",
    "DriverCTI": "counterexample to induction, reported as inconclusive",
}


def installed_leaves() -> set[str]:
    """The Lean leaves experimental-driver-install copies, braces expanded."""
    text = (HERE / "justfile").read_text()
    # Every .lean token up to the next recipe header, wherever it appears.
    body = text.split("\nexperimental-driver-install ", 1)[1]
    recipe = re.split(r"\n[A-Za-z][\w-]*(?: [^\n]*)?:\n", body, maxsplit=1)[0]
    leaves = set()
    for word in re.findall(r"[^\s\"'/$]*\.lean\b", recipe):
        m = re.fullmatch(r"(\w*)(?:\{([\w,]+)\})?(\w*)\.lean", word)
        require(m is not None, f"unparsed install entry {word}")
        for part in (m[2] or "").split(","):
            leaves.add(m[1] + part + m[3])
    require(len(leaves) > 10, "install copy list not found")
    return leaves


def reference_files(case: Case) -> list[str]:
    """The hand-written reference statements for a case's endpoints."""
    if case.name.startswith("rust_"):
        return ["rust"]
    if case.name.startswith("b0_"):
        return ["b0"]
    if case.name.startswith("m82_"):
        return ["m82", case.name]
    if case.name.startswith("finite_"):
        return ["finite"]
    if case.name == "filtered_closure":
        return ["filtered"]
    if case.name == "fixed_induction":
        return ["induction", "fixed_induction"]
    if case.name in ("parametric", "record"):
        return ["induction", "parametric"]
    return [case.name]


SPLICE = re.compile(r"^def (\w+)\b[^\n]*:= *\w+%$", re.M)


def spliced_names(work: Path) -> list[str]:
    """Definitions whose value an elaborator quotes from the private input,
    such as `def capture : Packet × Result := rustCapture%`."""
    names = []
    for path in sorted(work.glob("*.lean")):
        text = path.read_text()
        for m in SPLICE.finditer(text):
            opened = re.findall(r"^namespace ([\w.]+)$", text[:m.start()], re.M)
            require(bool(opened), f"{path.name}: spliced definition outside a namespace")
            names.append(f"{opened[-1]}.{m[1]}")
    return names


def check_coverage() -> None:
    """Every installed leaf either issues an audited claim or only proposes."""
    used = set()
    for case in CASES:
        for leaf in case.leaves:
            used.add("DriverSelect" if leaf == "InductionSelect" else leaf)
            if case.record and leaf in ("ParametricBase", "ParametricStep"):
                used.add(leaf.replace("Parametric", "Record"))
    missing = installed_leaves() - used - set(PROPOSAL_ONLY)
    require(not missing, f"installed leaves without an audit case: {sorted(missing)}")
    driver = (HERE / "driver.py").read_text()
    # The phases verify() runs, directly or through induction().
    phases = "".join(driver.split(f"\ndef {fn}(", 1)[1].split("\ndef ", 1)[0]
                     for fn in ("verify", "induction"))
    for leaf in PROPOSAL_ONLY:
        source = (HERE / f"{leaf}.lean").read_text()
        require("claim.json" not in source and "verified.json" not in source,
                f"proposal-only {leaf} writes a claim")
        require(f'"{leaf}"' not in phases, f"proposal-only {leaf} is a verify phase")
    for leaf in used:
        require(f'"{leaf}"' in driver or leaf.startswith("Record") or leaf == "DriverSelect",
                f"{leaf} is not a driver phase")


# The installed Rust search checker (#585). Each case audits the final
# endpoint the checker compiles for that packet, at its installation.
INSTALLED = [
    Case(f"rust_{model}", "", model, [], endpoints=["F0029.RustSearch.Run.verified"],
         summaries=["F0029.RustSearch.response"], allowlist="rust")
    for model in ("one_proc", "two_procs")
]
# Production endpoints audited on detached builds of other revisions (#577
# CP9). Each external case names the leaf modules to import, the lean path
# inside its build, and the source whose own inventory fixes its endpoints.
M82_RUN = "F0029.Induction.Run."
SI05 = "Independence.Selector."


@dataclass(frozen=True)
class External:
    case: Case
    tree: str
    imports: list[str]
    path: list[str]
    inventory: str
    # Endpoints audited here that the build's own inventory does not list.
    extra: tuple[str, ...] = ()


M82_FAMILIES = [
    ("publish", "ProductionEndpoints", ["checkedPublish"]),
    ("tcommit", "TcommitEndpoints", ["checkedCommit", "checkedManagers", "commitPolicy"]),
    ("bounded_publish", "BoundedEndpoints", ["checkedBounded", "checkedStamp", "stampAnchor"]),
]
EXTERNAL = [
    External(Case(f"m82_{family}", "", family, [],
                  endpoints=[M82_RUN + e for e in ["checkedExport", "slotAgreement", *own]],
                  allowlist=f"m82_{family}"),
             "m82", [leaf], [f"endpoints/{family}", f"family/{family}", "family/modules"],
             f"endpoints/{family}/{leaf}.lean")
    for family, leaf, own in M82_FAMILIES
] + [
    External(Case("si05", "", "", [],
                  endpoints=[SI05 + e for e in ["source", "inferred", "originalRecorded",
                                                "ofReduction", "Recorded.stable", "heldRecorded",
                                                "heldObservations", "collision", "rejectAlias"]]
                  + ["Independence.Discovery.independence"],
                  allowlist="si05"),
             "si05", ["SpecializationAudit", "SpecializationDiscoveryGate"], ["lib"],
             "formal/experimental/independence/SpecializationAudit.lean",
             ("Independence.Discovery.independence",)),
]


def external_inventory(ext: External, root: Path) -> list[str]:
    """The endpoints the external build itself audits: the `audit` commands of
    an M8.2 checker, or the axiom gate's declaration list of SI-05. A new one
    without a reviewed case fails."""
    text = (root / ext.inventory).read_text()
    if ext.tree == "m82":
        return [M82_RUN + n for n in re.findall(r"^run_cmd audit ``([\w.]+)$", text, re.M)]
    block = text.split("for decl in [", 1)[1].split("] do", 1)[0]
    return [SI05 + n for n in re.findall(r"``([\w.]+)", block)]


def external_subjects(ext: External, build: Path) -> list[str]:
    """The modules the external build made for this one request: every module
    of its own directories, which must not shadow the shared library."""
    if ext.tree != "m82":
        return []
    library = build / ext.path[-1]
    own = {o.stem: o.with_suffix(".lean") for p in ext.path[:-1] for o in (build / p).glob("*.olean")}
    subjects, todo = set(), list(ext.imports)
    while todo:
        m = todo.pop()
        if m in subjects or m not in own:
            continue
        subjects.add(m)
        todo += re.findall(r"^import (\w[\w.]*)", own[m].read_text(), re.M)
    for s in subjects:
        require(not (library / f"{s}.olean").exists(), f"{ext.case.name}: subject {s} is a library module")
    return sorted(subjects)


def external_case(runner: Path, root: Path, build: Path, out: Path, ext: External,
                  strict: bool) -> Path:
    """Audit one external leaf in a fresh directory, against its own build."""
    case = ext.case
    own = external_inventory(ext, root)
    require(own and len(own) == len(set(own)) and set(own).isdisjoint(ext.extra)
            and set(own) | set(ext.extra) == set(case.endpoints),
            f"{case.name}: the build audits {sorted(own)}, the reviewed case "
            f"{sorted(set(case.endpoints) - set(ext.extra))}")
    work = out / case.name
    work.mkdir()
    lane = Lane(runner, build / ext.path[-1], out / "audit")
    lane.path = ":".join([str(out / "audit")] + [str(build / p) for p in ext.path])
    leaf = "\nimport ".join(ext.imports)
    (work / "Audit.lean").write_text(audit_file(case, leaf, strict, [],
                                                external_subjects(ext, build)))
    lane.run(work, "Audit.lean", module=False)
    return work


# The downstream receipt interface must accept the shipped statement as is.
# The deadlock guards in the Rust conclusion are pinned off by align, which
# reaches the statement as Links.inventory. The IR guard reads the loaded
# context, so Links.loaded and loadKeepsProgram carry align's check of the
# packet program to it. Check all four in the kernel.
RECEIPT = """
namespace F0029.RustSearch.Run
example : ∃ s, ReceiptFor capture.1 capture.2 s := verified.receipt
end F0029.RustSearch.Run

namespace F0029.RustSearch
/-- A loop whose every step keeps the program ends with that program. -/
theorem forInKeepsProgram {q : SpockIR.Program} (l : List SpockIR.Const) (s r : SpockIR.Ctx)
    (f : SpockIR.Const → SpockIR.Ctx → SpockIR.M (ForInStep SpockIR.Ctx))
    (hf : ∀ k s t, s.prog = q → f k s = .ok t → t.value.prog = q)
    (hs : s.prog = q) (h : forIn l s f = .ok r) : r.prog = q := by
  induction l generalizing s with
  | nil => cases h; exact hs
  | cons k ks ih =>
    rw [List.forIn_cons] at h
    cases hk : f k s with
    | error e => rw [hk] at h; cases h
    | ok t =>
      rw [hk] at h
      have ht := hf k s t hs hk
      cases t with
      | done u => cases h; exact ht
      | yield u => exact ih u ht h

/-- A successful load keeps its input program and only appends constants. -/
theorem loadKeepsProgram {q : SpockIR.Program} {c : SpockIR.Ctx}
    (h : SpockIR.Ctx.load q = .ok c) : c.prog = q := by
  unfold SpockIR.Ctx.load at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i s hs
    cases h
    rw [← Array.forIn_toList] at hs
    refine forInKeepsProgram _ _ _ _ ?_ rfl hs
    intro k s t hp ht
    split at ht
    · split at ht
      · cases ht
      · cases ht; exact hp
    · split at ht
      · cases ht
      · cases ht; exact hp

theorem auditDeadlockOff {p} (a : Links p) : a.core.model.deadlock = false ∧
    a.core.source.frame.header.deadlock = false ∧ a.translation.model.M.deadlock = false ∧
    a.ir.prog.model.deadlock = false := by
  have ok := a.inventory
  rw [loadKeepsProgram a.loaded]
  unfold align at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at guard
    have h : a.core.model.deadlock = false := by simp_all
    exact ⟨h, h, by simp_all, by simp_all⟩
  · contradiction
end F0029.RustSearch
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
        self.modules = modules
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


def subject_modules(lane: Lane, work: Path, subjects: list[str]) -> list[str]:
    """The modules the driver built for this request, which the allowlist
    follows without admitting. Each must be built in the work directory and
    must not shadow a library module."""
    for s in subjects:
        require(not (lane.modules / f"{s}.olean").exists(),
                f"{work.name}: subject {s} is a library module")
        require((work / f"{s}.olean").is_file(), f"{work.name}: subject {s} was not built here")
    return subjects


def audit_file(case: Case, leaf: str, strict: bool, spliced: list[str],
               subjects: list[str]) -> str:
    """`spliced` names definitions an elaborator quoted from one request's
    private input. Only their values are left out of the digests. Every
    endpoint must equal its hand-written reference in statement_expected
    and stay inside its reviewed allowlist."""
    require(bool(case.allowlist), f"{case.name}: no reviewed allowlist")
    modules = ", ".join(lean_name(m) for m in subjects)
    endpoints = ", ".join(lean_name(e) for e in case.endpoints)
    summaries = ", ".join(lean_name(s) for s in case.summaries)
    quoted = ", ".join(lean_name(m) for m in sorted(spliced))
    references = ", ".join(
        f"({lean_name(e)}, `StatementReference.«{e}»)" for e in case.endpoints)
    texts = "\n".join((HERE / "statement_expected" / f"{r}.lean").read_text()
                      for r in reference_files(case))
    return f"""import {leaf}
import StatementAuditLedger
import StatementAllowlist

{texts}

open Lean Elab Command F0029.StatementAudit in
run_cmd do
  let endpoints : List Name := [{endpoints}]
  let summaries : List Name := [{summaries}]
  let spliced : List Name := [{quoted}]
  let lines ← liftTermElabM do
    let mut lines := #[]
    for e in endpoints do
      for l in ← inventory e (spliced := spliced) do lines := lines.push s!"{{e}}\\t{{l}}"
    for s in summaries do
      for l in ← inventory s true do lines := lines.push s!"{{s}}\\t{{l}}"
    return lines
  IO.FS.writeFile "inventory.txt" ("\\n".intercalate lines.toList ++ "\\n")
  let errors ← liftTermElabM <| check endpoints summaries F0029.StatementAudit.Ledger.{case.name}
    spliced (some [{references}])
    (some (F0029.StatementAudit.Allowlist.{case.allowlist}, [{modules}]))
  unless errors.isEmpty || !{str(strict).lower()} do
    throwError "statement audit failed for {case.name}:\\n{{"\\n".intercalate errors.toList}}"
  -- The policy is the reason the statements pass. Withholding an item this
  -- case does not need is recorded, since another case of the policy may
  -- need it. Listing one more module must fail here.
  let accepted ← liftTermElabM <| acceptedPolicyMutants endpoints [{modules}]
    F0029.StatementAudit.Allowlist.{case.allowlist} spliced
  IO.FS.writeFile "unneeded.txt" ("".intercalate (accepted.filter (·.startsWith "without")
    |>.map (· ++ "\\n")).toList)
  let extra := accepted.filter (·.startsWith "with module")
  unless extra.isEmpty || !{str(strict).lower()} do
    throwError "policy {case.allowlist} accepts its mutants:\\n{{"\\n".intercalate extra.toList}}"
"""


def run_case(lane: Lane, dump: Path, out: Path, case: Case, strict: bool,
             patched: dict[str, str] | None = None, folder: str | None = None) -> Path:
    """`patched` replaces template texts, for the mutation controls."""
    work = out / (folder or case.name)
    work.mkdir()
    if case.library:
        (work / "Audit.lean").write_text(audit_file(case, case.library, strict, [], []))
        lane.run(work, "Audit.lean", module=False)
        return work
    if case.fixture == "mutant":
        parametric_control(SPECS / "tcommit.spock", work)
        source = work / "mutant.spock"
    elif case.fixture == "prepared":
        source = record_fixtures(work)[0]
    elif case.constraint is None:
        source = SPECS / case.source
    else:
        source = work / "filtered.spock"
        source.write_text(filtered_source(case.constraint))
    (work / "surface.json").write_bytes(export(dump, source))
    if case.replay:
        # The driver's own family witness, as its verify phase receives it.
        plan = json.loads((work / "witness.json").read_text())
        payload = family_path(json.loads((work / "surface.json").read_text()), case.model, plan)
        (work / "size").write_text(str(payload.pop("size")))
        payload.pop("carrier")
        (work / "candidate.json").write_bytes(encode(payload))
    (work / "selection").write_text(case.model)
    (work / "limit").write_text(str(case.limit))
    (work / "family").write_text(case.family)
    if case.generator:
        shutil.copyfile(HERE / f"{case.generator}.lean", work / f"{case.generator}.lean")
        lane.run(work, f"{case.generator}.lean", module=False)
        require((work / "candidate.json").is_file(), f"{case.name}: no candidate")
    for leaf in case.leaves:
        template = "DriverSelect.lean" if leaf == "InductionSelect" else f"{leaf}.lean"
        if case.record and leaf in ("ParametricBase", "ParametricStep"):
            template = template.replace("Parametric", "Record")
        if patched and template in patched:
            (work / f"{leaf}.lean").write_text(patched[template])
        else:
            shutil.copyfile(HERE / template, work / f"{leaf}.lean")
        lane.run(work, f"{leaf}.lean", module=True)
    claim = json.loads((work / "claim.json").read_text())
    require(claim["selection"] == case.model, f"{case.name}: claim selection")
    # The fixtures are fixed, so every definition value is pinned, spliced or not.
    subjects = subject_modules(lane, work, case.leaves)
    (work / "Audit.lean").write_text(audit_file(case, case.leaves[-1], strict, [], subjects))
    lane.run(work, "Audit.lean", module=False)
    return work


def check_manifest(installation: Path) -> None:
    """The installed checker is the build its manifest records: every file of
    the installation is listed, with its SHA-256. The manifest itself is not
    tied to a reviewed source revision, and the host paths it lists (the
    toolchain, the runner) are not checked here."""
    hashes = json.loads((installation / "manifest.json").read_text())["hashes"]
    listed = {k: v for k, v in hashes.items() if not k.startswith("/")}
    present = {str(f.relative_to(installation)) for f in installation.rglob("*", recurse_symlinks=True)
               if f.is_file() and f.name != "manifest.json"}
    differ = sorted(k for k, v in listed.items()
                    if k not in present or hashlib.sha256((installation / k).read_bytes()).hexdigest() != v)
    unlisted = sorted(present - set(listed))
    require(not differ and not unlisted, "the installation differs from its manifest:\n"
            + "\n".join([f"changed {k}" for k in differ] + [f"unlisted {k}" for k in unlisted]))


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
    spliced = spliced_names(work)
    require(f"F0029.RustSearch.Run.capture" in spliced, "the packet quotation was not found")
    subjects = subject_modules(lane, work, ["RustSearchVerify"])
    text = audit_file(case, "RustSearchVerify", strict, spliced, subjects).replace(
        "import StatementAllowlist\n", "import StatementAllowlist\nimport RustSearchReceipt\n"
        + RECEIPT, 1)
    (work / "Audit.lean").write_text(text)
    lane.run(work, "Audit.lean", module=False)
    return work


def narrowed_domain() -> str:
    """ParametricStep with `0 < n` narrowed to `2 < n`. Sizes 1 and 2 drop
    out of the family claim, though every other text stays the same."""
    text = (HERE / "ParametricStep.lean").read_text()
    edits = [
        ("theorem everySize (n : Nat) (pos : 0 < n) :", "theorem everySize (n : Nat) (big : 2 < n) :"),
        ("  obtain ⟨preserve,localSafe⟩ := step n pos\n",
         "  have pos : 0 < n := Nat.zero_lt_of_lt big\n  obtain ⟨preserve,localSafe⟩ := step n pos\n"),
        ("theorem singleton : Result (instanceAtSize 1 (by decide)) := by\n"
         "  obtain ⟨c,_,_,h⟩ := everySize 1 (by decide)\n"
         "  rwa [Option.some.inj ((admitted 1 (by decide)).symm.trans h.checked)]\n", ""),
    ]
    for old, new in edits:
        require(text.count(old) == 1, f"narrowed domain control: {old!r} not found")
        text = text.replace(old, new)
    return text


def proof_side() -> str:
    """FiniteVerify with a premise over Pipeline.Exact, a helper that shares
    Pipeline.Model with the safety semantics but is no part of it. The
    pinned ledger rejects this mutant too; the control requires the
    allowlist's own error line, so it goes red without the allowlist."""
    text = (HERE / "FiniteVerify.lean").read_text()
    old = "theorem verified : graph.models.contains selection"
    require(text.count(old) == 1, "proof-side control: verified not found")
    premise = "(_ : Pipeline.Exact (compare : Nat → Nat → Ordering))"
    return text.replace(old, f"theorem verified {premise} :\n    graph.models.contains selection")


def rejected(lane: Lane, dump: Path, out: Path, name: str, template: str, text: str,
             markers: list[str]) -> None:
    """Run the named case on one mutated template, which the audit must reject
    with every marker in its failure."""
    case = next(c for c in CASES if c.name == name)
    try:
        run_case(lane, dump, out, case, True, {template: text}, f"{name}_mutant")
    except SystemExit as failure:
        # Lane.run keeps only the tail of Lean's output, so the audit step
        # is identified by its file, and each marker by its own error line.
        for marker in [f"{name}_mutant/Audit.lean exit 1", *markers]:
            require(marker in str(failure), f"{name} mutant failed otherwise: {failure}")
        return
    raise SystemExit(f"statement audit: the {name} mutant was accepted")


def mutation_controls(lane: Lane, dump: Path, out: Path) -> None:
    """Required red: a template mutation the old digest accepted, and a
    proof-side premise the allowlist must name. The field-precise form
    unfolds that premise, so it is named as a head the policy does not admit."""
    rejected(lane, dump, out, "parametric", "ParametricStep.lean", narrowed_domain(),
             ["statement audit failed for parametric", "everySize"])
    print("narrowed domain rejected", flush=True)
    rejected(lane, dump, out, "finite_closure", "FiniteVerify.lean", proof_side(),
             ["F0029.Finite.Run.verified: consumed Pipeline.Exact from Pipeline.Model"
              " is not admitted"])
    print("proof-side premise rejected", flush=True)
    # The harness fails closed on a case without a policy or a wrong subject.
    case = next(c for c in CASES if c.name == "finite_closure")
    refusals = [
        (lambda: audit_file(replace(case, allowlist=""), "FiniteVerify", True, [], []),
         "no reviewed allowlist"),
        (lambda: subject_modules(lane, out / case.name, ["FiniteVerdict"]), "is a library module"),
        (lambda: subject_modules(lane, out / case.name, ["Missing"]), "was not built here")]
    for attempt, why in refusals:
        try:
            attempt()
        except SystemExit as failure:
            require(why in str(failure), f"harness refused otherwise: {failure}")
            continue
        raise SystemExit(f"statement audit: the harness accepted a case that should fail: {why}")
    print("harness refused a missing policy and wrong subjects", flush=True)


def build_audit(lane: Lane, build: Path, controls: bool) -> None:
    """The audit and ledger modules, then the controls, which must pass."""
    build.mkdir()
    for module in ["StatementAudit", "StatementAuditLedger", "StatementAllowlist"]:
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
CONSUMERS["record"] = CONSUMERS["parametric"]
CONSUMERS["si05"] = {
    "Independence.Selector.ofReduction": "Independence.Selector.heldRecorded",
    "Independence.Selector.Recorded.stable": "Independence.Selector.heldObservations"}

INVENTORY = "driver.py:inventory"
TYPED = "each listed member is well typed"
REACH = "the guarantee quantifies over reachable states"
MEMBER = "the guarantee quantifies over each listed member"
TRACE = "conditions on the states of the reported trace"
RUST = r"^⊢>F0029\.RustSearch\.Established"
DEADLOCK = ("align, through Links.inventory, pins deadlock off for the core, source, "
            "translated and loaded IR models (auditDeadlockOff), so the claim says nothing "
            "about deadlock")
WITNESS = "a fact about the rows or trace the checker built, proved for that witness"
FILTER = "the stated meaning excludes states the model constraints reject"

# Every guarantee leaf the reviewed statements state (#577): one row per
# case, endpoint and occurrence, with the digest of that leaf alone and its
# printed text. --ledger refuses an obligation this table does not pin, so a
# leaf whose term changes cannot enter a regenerated ledger unreviewed, even
# under an unchanged key. A digest is the term's own 32-bit hash, then the
# hash of every definition it mentions; the SHA-256 of the whole printed
# term and the elided print must match as well. What a pin does not cover
# is residual gap 1 of docs/research/577-signoff.md: a change the table
# shows still needs a reviewer who reads it. Only --obligations rewrites
# the table; a reviewer signs its diff.
OBLIGATIONS = HERE / "statement_expected" / "obligations.tsv"
OBLIGATION = ('.semantic "a guarantee the statement states, pinned by '
              'statement_expected/obligations.tsv"')
Obligations = dict[tuple[str, str, str], tuple[str, str, str]]
DIGEST = re.compile(r"[0-9a-f]{16}(\.[0-9a-f]{16})?")
SHA256 = re.compile(r"[0-9a-f]{64}")


def read_obligations(path: Path = OBLIGATIONS) -> Obligations:
    """(case, endpoint, key) to (digest, SHA-256 of the whole printed term,
    elided print)."""
    table: Obligations = {}
    for line in path.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        case, endpoint, key, digest, sha, detail = line.split("\t", 5)
        require((case, endpoint, key) not in table, f"obligation listed twice: {case} {endpoint} {key}")
        require(DIGEST.fullmatch(digest) is not None and SHA256.fullmatch(sha) is not None,
                f"malformed obligation row: {case} {endpoint} {key}")
        table[(case, endpoint, key)] = (digest, sha, detail)
    return table


def stated_obligations(case: str, rows: list[str]) -> Obligations:
    """The obligation rows of one case's inventory. An obligation row ends
    with the whole printed term, which only its SHA-256 leaves."""
    stated: Obligations = {}
    for row in rows:
        endpoint, kind, key, digest, rest = row.split("\t", 4)
        if kind != "obligation":
            continue
        detail, sep, full = rest.partition("\t")
        require(bool(sep) and "\t" not in full and bool(full),
                f"{case}: {endpoint} obligation {key} has no whole print")
        require((case, endpoint, key) not in stated, f"{case}: {endpoint} obligation {key} twice")
        stated[(case, endpoint, key)] = (digest, hashlib.sha256(full.encode()).hexdigest(), detail)
    return stated


def obligation_changes(case: str, stated: Obligations, reviewed: Obligations) -> list[str]:
    """Each obligation of `case` that the reviewed table does not pin: a new
    key, a moved digest, a changed print under the same key, or a reviewed
    row no longer stated."""
    changes = []
    for k, (digest, sha, detail) in stated.items():
        if k not in reviewed:
            changes.append(f"{case}: {k[1]} new {k[2]} {digest}: {detail}")
            continue
        was, was_sha, was_detail = reviewed[k]
        if was != digest:
            changes.append(f"{case}: {k[1]} moved {k[2]} {was} -> {digest}: "
                           f"{was_detail} -> {detail}")
        elif was_sha != sha or was_detail != detail:
            changes.append(f"{case}: {k[1]} reprinted {k[2]} {was_sha[:16]} -> {sha[:16]}: "
                           f"{was_detail} -> {detail}")
    for k, (digest, _, detail) in reviewed.items():
        if k[0] == case and k not in stated:
            changes.append(f"{case}: {k[1]} dropped {k[2]} {digest}: {detail}")
    return changes


def check_stated(works: dict[str, Path]) -> None:
    """Each strict run states exactly the reviewed obligations, prints
    included, so neither a regenerated ledger nor a doctored table row
    can stand in for what the run itself found."""
    reviewed = read_obligations()
    changes = []
    for name, work in works.items():
        rows = (work / "inventory.txt").read_text().splitlines()
        changes += obligation_changes(name, stated_obligations(name, rows), reviewed)
    require(not changes, "the run states obligations the reviewed table does not pin:\n"
            + "\n".join(changes))


def case_inventories(runs: list[Path]) -> list[tuple[Case, list[str]]]:
    """Exactly one inventory of every case, in ledger order."""
    out = []
    for case in CASES + INSTALLED + [e.case for e in EXTERNAL]:
        found = [run / case.name / "inventory.txt" for run in runs
                 if (run / case.name / "inventory.txt").is_file()]
        require(len(found) == 1, f"{case.name}: need exactly one inventory")
        out.append((case, found[0].read_text().splitlines()))
    return out


def write_obligations(runs: list[Path]) -> None:
    """Rewrite the reviewed obligation table from inventory runs and print
    every change. This is the review step: sign the diff, then --ledger."""
    reviewed = read_obligations()
    lines = ["# case\tendpoint\tkey\tdigest\tsha256 of the whole print\tleaf. Rewritten only by "
             "statement_audit.py --obligations; review every change."]
    changes = []
    for case, rows in case_inventories(runs):
        stated = stated_obligations(case.name, rows)
        changes += obligation_changes(case.name, stated, reviewed)
        lines += ["\t".join([*k, *v]) for k, v in stated.items()]
    OBLIGATIONS.write_text("\n".join(lines) + "\n")
    print(f"{len(lines) - 1} obligations, {len(changes)} changed", flush=True)
    for change in changes:
        print(change, flush=True)


# (kind, key pattern, discharge). The first match wins. A finding that
# matches no rule cannot enter the ledger, so the audit fails on it. A
# pattern that starts with @cases@ applies only to the cases it matches.
M82 = r"^⊢>Pipeline\.Surface\.ElabSafe>Pipeline\.Safe"
NOTDEAD = M82 + r">Pipeline\.Model\.Local>Pipeline\.Model\.NotDead Eq$"
SI05_RECORDED = r"^⊢>Independence\.Selector\.Recorded"
RULES: list[tuple[str, str, str]] = [
    # M8.2 production families (60f366d42).
    ("hypothesis", r"@m82_.*@^#[02] data Nat$", "domain:every family size and slot index"),
    ("hypothesis", r"@m82_.*@^#3 data TypedTLA\.Val$", "domain:every state value"),
    ("conditional", r"@m82_.*@" + M82 + r">Pipeline\.Model\.Global Membership\.mem$",
     "semantic:" + MEMBER),
    ("conditional", r"@m82_.*@" + M82 + r" TypedTLA\.Reachable$", "semantic:" + REACH),
    ("conditional", r"@m82_.*@" + M82 + r">Pipeline\.Model\.Local>Pipeline\.Model\.Holds "
     r"Membership\.mem$", "semantic:" + MEMBER),
    ("conditional", r"@m82_publish@" + NOTDEAD,
     "semantic:the guarantee excludes deadlock only if the elaborated model enables its "
     "deadlock check; no publish endpoint states that flag"),
    ("conditional", r"@m82_bounded_publish@" + NOTDEAD,
     "semantic:checkedStamp states that the family model enables its deadlock check"),
    ("conditional", r"@m82_tcommit@" + NOTDEAD,
     "semantic:commitPolicy states that the family model disables its deadlock check, so the "
     "claim says nothing about deadlock"),
    ("conditional", r"@m82_.*@^⊢ Eq$",
     "semantic:the generated-predicate clause applies only when the plan has one"),
    # SI-05 gate (26314a8c1). Every binder is one the theorem quantifies over.
    ("hypothesis", r"@si05@^#\d+ (data|instance) ", "domain:every argument the SI-05 theorem "
     "quantifies over"),
    # A lemma's premises are closed by the endpoint that applies it; the
    # schedule memberships are the claim's own domain.
    ("hypothesis", r"@si05@^#2 prop ∀$", "construction"),
    ("hypothesis", r"@si05@^#(4 prop Independence\.Selector\.Recorded|[89] prop "
     r"Independence\.Source\.Fits)$", "construction"),
    ("hypothesis", r"@si05@^#(5|6|7|10|11|12|13) prop (Membership\.mem|HasSubset\.Subset)$",
     "domain:the claim covers each schedule that retains the site"),
    ("hypothesis", r"@si05@^#5 prop Eq$",
     "domain:independence is claimed for an assessment the gate accepted"),
    ("conditional", r"@si05@" + SI05_RECORDED + r" (Independence\.Source\.Fits|Membership\.mem)$",
     "semantic:Recorded quantifies over every fitting schedule and its members"),
    ("conditional", r"@si05@" + SI05_RECORDED + r"∃\.Independence\.Profile\.inputs Membership\.mem$",
     "semantic:Recorded quantifies over each input of the selected profile"),
    ("conditional", r"@si05@" + SI05_RECORDED + r"\.Independence\.Profile\.Present\.writes "
     r"stuck Independence\.Sites\.recorded$",
     "semantic:the recorded writes are Sites.recorded, a recursion over the schedule"),
    ("conditional", r"@si05@^⊢>Independence\.Selector\.mismatch stuck "
     r"Independence\.Selector\.mismatch\.match_1$",
     "semantic:the alias witness splits on the checker's result for the aliased declaration"),
    ("conditional", r"@si05@^⊢>Independence\.Selector\.mismatch\|Independence\.Selector\."
     r"mismatch\.match_1#0>Not Independence\.Source\.reads$",
     "semantic:the alias witness states that the profile does not read its recorded result"),
    ("conditional", r"@si05@^⊢>Not Independence\.Selector\.Recorded$",
     "semantic:the negative control states that the aliased declaration is not recorded"),
    ("statement", r"^⊢$", "semantic:the reviewed statement with its non-core definitions"),
    # Only these data heads. A Subtype or any other new head stays unclassified.
    ("hypothesis", r"^#\d+ data (F0029\.(Assignment|Finite\.Candidate|Kind|Machine\.Checked|"
     r"Machine\.Constrained|Scope|Term)|Nat|String|Surface\.Graph)$",
     "domain:subject data fixed by the consumer"),
    ("hypothesis", r"^#3 data ∀$", "domain:the invariant conclude proves, fixed by the consumer"),
    ("hypothesis", r"#1 prop LT\.lt$", "domain:the family claim covers every positive size"),
    ("hypothesis", r"^#3 prop F0029\.(Assignment\.)?Valid$",
     "domain:translation is claimed only for a well-typed input"),
    ("hypothesis", r"#\d+ prop ", "construction"),
    ("field", r"#\d+\.", "construction"),
    # The installed Rust endpoint has no hypotheses. Its conclusion opens
    # Evidence, whose constructor facts are guarantees about the rows or
    # trace the checker produced. No driver.py check runs on this path.
    ("conditional", RUST + r".*(Quiet|NotDead|Source\.safe|IRLocal\.quiet) Eq( #\d+)?$",
     "semantic:" + DEADLOCK),
    ("conditional", RUST + r".*(InitOk|StepOk|IRSafe\.init|IRLocal\.steps|CoverOK\.init) Eq$",
     "semantic:" + FILTER),
    ("conditional", RUST + r".* (TypedTLA\.Reachable|Pipeline\.Lowering\.IRReach|"
     r"SourceSem\.Reachable|Pipeline\.Model\.(Init|Next))$", "semantic:" + REACH),
    ("conditional", RUST + r".* Membership\.mem( #\d+)?$", "semantic:" + MEMBER),
    ("conditional", RUST + r".*\.Pipeline\.Model\.Typed\.\w+ ", "semantic:" + TYPED),
    ("conditional", RUST + r".* Ne$", "semantic:step properties exclude stuttering steps"),
    ("conditional", RUST + r".*Explains\.", "semantic:" + TRACE),
    # The packet stays folded, so a match on it is stuck. The split is a
    # finding, and its branches are opened and audited too. Each is a fact
    # about that packet, stated by the definition named.
    ("conditional", RUST + r"∃\.F0029\.RustSearch\.Links\.observation>F0029\.RustSearch\.Observed "
     r"stuck F0029\.RustSearch\.Observed\.match_1$",
     "semantic:the engine observation is the quoted packet's own"),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.closure#14\.SourceSem\.Domain\.FiniteClaim\."
     r"safe>SourceSem\.Safe stuck SourceSem\.Safe\.match_1$",
     "semantic:the quoted model is safe in the source semantics"),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.(closure#15|invariant#23)>"
     r"SourceSem\.Outcome\.Agrees stuck SourceSem\.Outcome\.Agrees\.match_1$",
     "semantic:the binding has the quoted model's slots and deadlock policy"),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#13>F0029\.RustSearch\.Replay "
     r"stuck F0029\.RustSearch\.Replay\.match_1$", "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#21\.SourceSem\.Outcome\."
     r"FiniteViolation\.replay>SourceSem\.Replay stuck SourceSem\.Replay\.match_1$", "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#22>SourceSem\.EngineNames "
     r"stuck SourceSem\.engineNames\.match_1$", "semantic:" + WITNESS),
    # Recursion stuck on the rows or trace the checker built. Each rule names
    # the definition that is stuck and the head it is stuck on.
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.closure#(6\.CertifiedRun\.CoverOK\.(init|"
     r"rows\.Pipeline\.Lowering\.IRLocal\.(holds|steps))|8\.Pipeline\.Lowering\.IRSafe\.(init|local_\."
     r"Pipeline\.Lowering\.IRLocal\.(holds|steps)))>Pipeline\.Lowering\.IRHolds "
     r"stuck Pipeline\.Lowering\.InTy$", "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#13>F0029\.RustSearch\.Replay"
     r"\|F0029\.RustSearch\.Replay\.match_1#1 stuck F0029\.RustSearch\.Path$", "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#21\.SourceSem\.Outcome\."
     r"FiniteViolation\.replay>SourceSem\.Replay\|SourceSem\.Replay\.match_1#0 stuck SourceSem\.Path$",
     "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#16>F0029\.RustSearch\.NamedFailure "
     r"stuck Pipeline\.IsTraceC$", "semantic:" + WITNESS),
    ("conditional", RUST + r"\|F0029\.RustSearch\.Evidence\.invariant#17\.F0029\.Finite\.Certified\."
     r"result>F0029\.Finite\.Meaning stuck (Pipeline\.IsTrace|F0029\.Machine\.Source\.trace)$",
     "semantic:" + WITNESS),
    ("conditional", RUST + r".*unwitnessed>Not Exists$",
     "semantic:the claim states that no witness of a violation exists"),
    # A generic lemma splits on its candidate, and its failure branch is
    # stuck on its trace. Each consumer fixes the candidate, so the split and
    # the trace reduce there and are audited in full.
    ("conditional", r"^⊢\.F0029\.Finite\.Certified\.result>F0029\.Finite\.Meaning "
     r"stuck F0029\.Finite\.instToExprCandidate\.toExpr\.match_1$", "construction"),
    ("conditional", r"^⊢\.F0029\.Finite\.Filtered\.CertifiedFiltered\.result>"
     r"F0029\.Finite\.Filtered\.MeaningFiltered stuck F0029\.Finite\.Filtered\.acceptsFiltered\.match_1$",
     "construction"),
    ("conditional", r"^⊢\.F0029\.Finite\.(Filtered\.CertifiedFiltered\.result>F0029\.Finite\.Filtered\."
     r"MeaningFiltered\|F0029\.Finite\.Filtered\.acceptsFiltered\.match_1#1\.F0029\.Finite\.Certified\."
     r"result>F0029\.Finite\.Meaning|Certified\.result>F0029\.Finite\.Meaning\|F0029\.Finite\."
     r"instToExprCandidate\.toExpr\.match_1#1)>F0029\.Finite\.Explains "
     r"stuck F0029\.Finite\.instReprFailure\.repr\.match_1$", "semantic:" + TRACE),
    ("conditional", r"^⊢\.F0029\.Finite\.Certified\.result>F0029\.Finite\.Meaning"
     r"\|F0029\.Finite\.instToExprCandidate\.toExpr\.match_1#1 "
     r"stuck (Pipeline\.IsTrace|F0029\.Machine\.Source\.trace)$", "construction"),
    ("conditional", r"^⊢\.F0029\.Finite\.Filtered\.CertifiedFiltered\.result>"
     r"F0029\.Finite\.Filtered\.MeaningFiltered\|F0029\.Finite\.Filtered\.acceptsFiltered\.match_1#1"
     r"( stuck Pipeline\.IsTraceC|\.F0029\.Finite\.Certified\.result>F0029\.Finite\.Meaning "
     r"stuck (Pipeline\.IsTrace|F0029\.Machine\.Source\.trace))$", "construction"),
    ("conditional", r"\.Pipeline\.Model\.Typed\.\w+ ", "semantic:" + TYPED),
    ("conditional", r"Pipeline\.Model\.(NotDead|Quiet) Eq$", "runtime:" + INVENTORY),
    ("conditional", r"Source\.safe Eq$", "runtime:" + INVENTORY),
    ("conditional", r"Pipeline\.Model\.Quiet Eq #2$", "runtime:" + INVENTORY),
    ("conditional", r"(Pipeline\.SafeC?|Source\.safe) TypedTLA\.Reachable$", "semantic:" + REACH),
    ("conditional", r"(Global|GlobalC|Holds|StepHolds|Source\.safe|FilteredSource\.holds) "
     r"Membership\.mem( #\d+)?$", "semantic:" + MEMBER),
    ("conditional", r"Explains[.|]", "semantic:" + TRACE),
    ("conditional", r">Not (F0029\.Machine\.Source\.safe|F0029\.Machine\.FilteredSource\.safe|"
     r"Pipeline\.Safe|Pipeline\.SafeC|Pipeline\.Lowering\.IRSafe)$",
     "semantic:a violation states that the model is not safe"),
    ("conditional", r"(FilteredSource\.valid|InitOk|StepOk) Eq( #\d+)?$", "runtime:" + INVENTORY),
    ("conditional", r"(GlobalC|LocalC) Pipeline\.Model\.(Init|Next)$", "semantic:" + REACH),
    ("conditional", r"FilteredSource\.safe F0029\.Machine\.Source\.(starts|follows)$",
     "semantic:" + REACH),
    ("conditional", r"StepOk Ne$", "semantic:step properties exclude stuttering steps"),
    ("decidable", r".", "kernel"),
]


def classify(case: str, endpoint: str, kind: str, key: str,
             used: set[int] | None = None) -> str | None:
    for i, (rule_kind, pattern, discharge) in enumerate(RULES):
        if pattern.startswith("@"):
            scope, pattern = pattern[1:].split("@", 1)
            if not re.fullmatch(scope, case):
                continue
        if rule_kind == kind and re.search(pattern, key):
            if used is not None:
                used.add(i)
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
    changes = []
    used: set[int] = set()
    reviewed = read_obligations()
    inventories = case_inventories(runs)
    unknown = {k[0] for k in reviewed} - {case.name for case, _ in inventories}
    require(not unknown, f"reviewed obligations of unknown cases: {sorted(unknown)}")
    for case, rows in inventories:
        lines.append(f"def {case.name} : List Entry := [")
        changes += obligation_changes(case.name, stated_obligations(case.name, rows), reviewed)
        for row in rows:
            endpoint, kind, key, digest, _ = row.split("\t", 4)
            if kind == "obligation":
                discharge = OBLIGATION
            else:
                discharge = classify(case.name, endpoint, kind, key, used)
            if discharge is None:
                missing.append(f"{case.name}: {endpoint} {kind} {key}")
                continue
            lines.append(f"  ⟨`{endpoint}, .{kind}, {json.dumps(key, ensure_ascii=False)}, "
                         f"\"{digest}\", {discharge}⟩,")
        if lines[-1].endswith(","):
            lines[-1] = lines[-1][:-1]
        lines.append("]\n")
    require(not missing, "unclassified findings:\n" + "\n".join(missing))
    require(not changes, "obligations the reviewed table does not pin; review them with "
            "experimental-statement-obligations:\n" + "\n".join(changes))
    # A rule that classifies nothing would admit a future finding unreviewed.
    dead = [RULES[i][1] for i in range(len(RULES)) if i not in used]
    require(not dead, "rules that match no finding:\n" + "\n".join(dead))
    path = HERE / "StatementAuditLedger.lean"
    text = path.read_text()
    head = text.split("-- generated\n", 1)[0]
    path.write_text(head + "-- generated\n" + "\n".join(lines) + "end F0029.StatementAudit.Ledger\n")


RUNTIME = re.compile(r'\.runtime "driver\.py:([a-z_]+)"')
OBLIGATION_ROW = re.compile(r'^  ⟨`([^,]+), \.obligation, ("(?:[^"\\]|\\.)*"), "([0-9a-f.]+)", ', re.M)


def check_obligation_table() -> None:
    """The ledger's obligation rows are exactly the reviewed table's, so a
    ledger edited by hand cannot drop or move a signed leaf either."""
    ledger = (HERE / "StatementAuditLedger.lean").read_text()
    blocks = dict(re.findall(r"^def (\w+) : List Entry := \[(.*?)^\]", ledger, re.M | re.S))
    rows = {(case, ep, json.loads(key), digest) for case, block in blocks.items()
            for ep, key, digest in OBLIGATION_ROW.findall(block)}
    table = {(c, e, k, d) for (c, e, k), (d, _, _) in read_obligations().items()}
    require(rows == table, "ledger obligations differ from statement_expected/obligations.tsv:\n"
            + "\n".join(f"{'ledger only' if r in rows else 'table only'} {r}"
                         for r in sorted(rows ^ table)[:20]))


def check_runtime_names() -> None:
    """A runtime discharge must name a check that runs on that case's path.
    driver.py checks run only for the driver's cases. The installed Rust
    checker runs no driver.py code, so its cases may cite no runtime check."""
    ledger = (HERE / "StatementAuditLedger.lean").read_text()
    driver = (HERE / "driver.py").read_text()
    blocks = dict(re.findall(r"^def (\w+) : List Entry := \[(.*?)^\]", ledger, re.M | re.S))
    require(set(blocks) == {c.name for c in CASES + INSTALLED + [e.case for e in EXTERNAL]},
            "ledger cases differ")
    names = set()
    for case in CASES + INSTALLED + [e.case for e in EXTERNAL]:
        cited = set(RUNTIME.findall(blocks[case.name]))
        require(blocks[case.name].count(".runtime") == len(RUNTIME.findall(blocks[case.name])),
                f"{case.name}: runtime check outside driver.py")
        require(case in CASES or not cited, f"{case.name}: driver.py never runs on this path")
        names |= cited
    require(bool(names), "ledger names no runtime check")
    for name in sorted(names):
        require(re.search(rf"^def {name}\(", driver, re.M) is not None,
                f"runtime check driver.py:{name} does not exist")


def check_policies(works: dict[str, Path]) -> None:
    """Every listed module and entry of a policy is needed by some case that
    uses it. Run only once all of a policy's cases have run."""
    for policy in {c.allowlist for c in CASES + INSTALLED + [e.case for e in EXTERNAL]}:
        users = [c.name for c in CASES + INSTALLED + [e.case for e in EXTERNAL]
                 if c.allowlist == policy]
        if not all(u in works for u in users):
            continue
        unneeded = set.intersection(*(set((works[u] / "unneeded.txt").read_text().split("\n")) - {""}
                                      for u in users))
        require(not unneeded, f"policy {policy} lists what no case needs: {sorted(unneeded)}")


def finish_strict(works: dict[str, Path], runtime_names: bool) -> None:
    """The checks every strict mode ends with, once its cases have run. The
    external builds compile no runtime, so they skip its names."""
    if runtime_names:
        check_runtime_names()
    check_obligation_table()
    check_stated(works)
    check_policies(works)


def main() -> None:
    if sys.argv[1] == "--ledger":
        write_ledger([Path(a) for a in sys.argv[2:]])
        return
    if sys.argv[1] == "--obligations":
        write_obligations([Path(a) for a in sys.argv[2:]])
        return
    if sys.argv[1] == "--external":
        strict = sys.argv[2] != "--inventory"
        args = sys.argv[2 if strict else 3:]
        runner, m82, si05_root, si05, out = (Path(a) for a in args[:5])
        only = args[5:]
        require(runner.name == "lane_lean.py" and (m82 / "family/modules").is_dir()
                and (si05 / "lib").is_dir(), "arguments")
        require(not out.exists(), f"{out} exists")
        out.mkdir(parents=True)
        build_audit(Lane(runner, m82 / "family/modules", out / "audit"), out / "audit", False)
        works: dict[str, Path] = {}
        for ext in EXTERNAL:
            if only and ext.case.name not in only:
                continue
            # An M8.2 build keeps its checker sources beside the endpoints.
            root, build = (m82, m82) if ext.tree == "m82" else (si05_root, si05)
            works[ext.case.name] = external_case(runner, root, build, out, ext, strict)
            print(ext.case.name, "audited",
                  sum(1 for _ in (works[ext.case.name] / "inventory.txt").open()),
                  "findings", flush=True)
        if strict:
            finish_strict(works, runtime_names=False)
        return
    if sys.argv[1] == "--installed":
        strict = sys.argv[2] != "--inventory"
        runner, installation, runs, out = (Path(a) for a in sys.argv[2 if strict else 3:])
        require(runner.name == "lane_lean.py" and (installation / "manifest.json").is_file()
                and runs.is_dir(), "arguments")
        require(not out.exists(), f"{out} exists")
        if strict:
            check_manifest(installation)
        out.mkdir(parents=True)
        lane = Lane(runner, installation / "modules", out / "audit")
        build_audit(lane, out / "audit", strict)
        works = {}
        for case in INSTALLED:
            work = works[case.name] = installed_case(lane, installation, runs, out, case, strict)
            print(case.name, "audited", sum(1 for _ in (work / "inventory.txt").open()),
                  "findings", flush=True)
        if strict:
            finish_strict(works, runtime_names=True)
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
    works = {}
    for case in CASES:
        if only and case.name not in only:
            continue
        work = works[case.name] = run_case(lane, dump, out, case, strict)
        print(case.name, "audited", sum(1 for _ in (work / "inventory.txt").open()), "findings",
              flush=True)
    if strict:
        finish_strict(works, runtime_names=True)
        if not only:
            check_coverage()
            mutation_controls(lane, dump, out)


if __name__ == "__main__":
    main()
