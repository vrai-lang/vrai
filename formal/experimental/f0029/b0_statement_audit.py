"""Statement audit of the vrai.b0-source/1 product claim (#577 method).

Each case audits `Run.sourceReading` on one retained packet compiled by the
sealed source installation (pin SOURCE_PIN), with its own reviewed ledger
(StatementAuditLedgerB0.lean), obligation table
(statement_expected/b0_obligations.tsv) and module policy
(StatementAllowlistB0.lean). The #577 cases, ledger and table are untouched.

    b0_statement_audit.py [--inventory] RUNNER BUILD OUT
    b0_statement_audit.py --obligations RUN
    b0_statement_audit.py --ledger RUN

BUILD holds `install/checker` (the source installation, which strict runs
check against its manifest) and one packet directory per case, compiled
against its modules as rust_search_check.versioned does.
"""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import statement_audit as sa

HERE = Path(__file__).resolve().parent
SOURCE_PIN = "aa25795730d5de16accf0f105272f20862f444b8c1e7fa57a72ea654a612e38a"
CONTRACT = "vrai.b0-source/1"
# formal/experimental/f0029/B0V1Reading.lean at codex/b0 cd26ecc94.
READING = "34aba5ca13d0599af35f624cdbf19116697794f77253c9a1c74d2087d1318a81"
ENDPOINT = "F0029.RustSearch.Run.sourceReading"
CASES = [sa.Case(f"b0_{m}", "", f"b0_{m}", [], endpoints=[ENDPOINT], allowlist="b0")
         for m in ("safe", "bad")]
# The per-request leaves the installation compiles (versioned), and the
# unsigned reading. They are subjects: followed, never admitted.
LEAVES = ["B0V1Select", "B0V1Kernel", "RustSearchVerify", "B0V1Audit"]
SUBJECTS = ["B0V1Kernel", "RustSearchVerify", "B0V1Reading"]
SPLICED = {"RustSearchVerify": "F0029.RustSearch.Run.capture",
           "B0V1Kernel": "F0029.RustSearch.Kernel.proposedPacket"}
ISSUING = ["example : CheckedPacket contract capture.1 capture.2 := verified",
           '#eval IO.FS.writeFile "contract" contract']
LEDGER = HERE / "StatementAuditLedgerB0.lean"
POLICY = HERE / "StatementAllowlistB0.lean"
OBLIGATIONS = HERE / "statement_expected" / "b0_obligations.tsv"
OBLIGATION = ('.semantic "a guarantee the statement states, pinned by '
              'statement_expected/b0_obligations.tsv"')

# (kind, key pattern, discharge), as statement_audit.RULES. The first match
# wins; a finding no rule matches cannot enter the ledger.
V = r"^⊢\.F0029\.B0\.V1\.Certifies\.verdict>F0029\.B0\.V1\.Verdict"
CLOSURE = V + r"\|F0029\.B0\.V1\.Verdict\.match_1#0\."
FAILURE = V + r"\|F0029\.B0\.V1\.Verdict\.match_1#1"
SPLIT = r"^⊢\|F0029\.RustSearch\.Run\.sourceReading\.match_1"
RULES: list[tuple[str, str, str]] = [
    ("statement", r"^⊢$", "semantic:the reviewed statement with its non-core definitions"),
    # The packet stays folded, so a match on it is stuck. Each split is a
    # finding, and its branches are opened and audited too.
    ("conditional", r"^⊢ stuck F0029\.RustSearch\.Run\.sourceReading\.match_1$",
     "semantic:the reading splits on the checked result: safe for a closure, unsafe for an "
     "invariant failure"),
    ("conditional", V + r" stuck F0029\.B0\.V1\.Verdict\.match_1$",
     "semantic:the verdict pairs the summary with the receipt claim; any other pair is False"),
    ("conditional", r"^⊢>SourceSem\.Outcome\.Agrees stuck SourceSem\.Outcome\.Agrees\.match_1$",
     "semantic:agreement holds only if the model loads, and then fixes its slots and deadlock "
     "policy"),
    ("conditional", r"(" + SPLIT + r"#0>|" + CLOSURE + r"SourceSem\.Domain\.FiniteClaim\.safe>)"
     r"SourceSem\.Safe stuck SourceSem\.Safe\.match_1$",
     "semantic:safety holds only if the model loads, so an unloadable model is not safe"),
    ("conditional", r"(" + SPLIT + r"#0>|" + CLOSURE + r"SourceSem\.Domain\.FiniteClaim\.safe>)"
     r"SourceSem\.Safe\|SourceSem\.Safe\.match_1#0 SourceSem\.Reachable$", "semantic:" + sa.REACH),
    ("conditional", r"(" + SPLIT + r"#1|" + FAILURE + r")>Not SourceSem\.Safe$",
     "semantic:a violation states that the model is not safe"),
    ("conditional", r"\.F0029\.B0\.V1\.Certifies\.selected>F0029\.B0\.(SpecB0>F0029\.B0\.WellFormed|"
     r"Within) Membership\.mem$", "semantic:" + sa.MEMBER),
    ("conditional", r"\.F0029\.B0\.V1\.Certifies\.selected>F0029\.B0\.Within>F0029\.B0\.Fits Eq$",
     "semantic:each listed member that has the field fits the installed bound"),
    ("conditional", CLOSURE + r"SourceSem\.Closure\.(starts|closed|clean) Membership\.mem( #2)?$",
     "semantic:the closure quantifies over the initial states, its rows and their successors"),
    ("conditional", r"(" + CLOSURE + r"SourceSem\.Domain\.FiniteClaim|" + FAILURE
     + r"\.SourceSem\.Outcome\.FiniteViolation)\.admitted>Scope\.InScope Membership\.mem$",
     "semantic:admission quantifies over every entry of the scope catalog"),
    ("conditional", r"(" + CLOSURE + r"SourceSem\.Domain\.FiniteClaim|" + FAILURE
     + r"\.SourceSem\.Outcome\.FiniteViolation)\.unwitnessed>Not Exists$",
     "semantic:the claim states that no scope refusal of the invocation is witnessed"),
    ("conditional", FAILURE + r"\.SourceSem\.Outcome\.FiniteViolation\.replay>SourceSem\.Replay"
     r"( stuck SourceSem\.Replay\.match_1|\|SourceSem\.Replay\.match_1#0 stuck SourceSem\.Path)$",
     "semantic:" + sa.WITNESS),
    ("conditional", FAILURE + r">SourceSem\.EngineNames stuck SourceSem\.engineNames\.match_1$",
     "semantic:" + sa.WITNESS),
]


def require(ok: bool, reason: str) -> None:
    sa.require(ok, reason)


def custody(build: Path, case: sa.Case) -> Path:
    """The packet directory was compiled by the pinned source installation:
    its leaves are the installation's bytes, the issuing contract is the
    reviewed one, and the issued result is the proposed one."""
    checker = build / "install/checker"
    require((checker / "sources.sha256").read_text().strip() == SOURCE_PIN,
            "the installation is not the sealed source profile")
    run = build / case.model
    for leaf in LEAVES:
        require((run / f"{leaf}.lean").read_bytes()
                == (checker / "front/source" / f"{leaf}.lean").read_bytes(),
                f"{case.name}: {leaf}.lean is not the installed leaf")
        require((run / f"{leaf}.olean").is_file(), f"{case.name}: {leaf} was not compiled")
    require(hashlib.sha256((run / "B0V1Reading.lean").read_bytes()).hexdigest() == READING,
            f"{case.name}: B0V1Reading.lean differs from the audited source at cd26ecc94")
    require((run / "contract").read_text() == CONTRACT, f"{case.name}: issuing contract")
    require((run / "verified.json").read_bytes() == (run / "proposal.json").read_bytes(),
            f"{case.name}: verified and proposed results disagree")
    # What b0Reading needs from issuance: the issuing leaf checks the type
    # of `verified` for every request and exports that contract.
    issuing = (run / "B0V1Audit.lean").read_text()
    for line in ISSUING:
        require(issuing.count(line + "\n") == 1, f"{case.name}: B0V1Audit.lean lacks {line!r}")
    for leaf, name in SPLICED.items():
        short = name.rsplit(".", 1)[1]
        require(re.search(rf"^def {short} : Packet × Result := rustCapture%$",
                          (run / f"{leaf}.lean").read_text(), re.M) is not None,
                f"{case.name}: the packet quotation {name} was not found")
    return run


AGREES = "      SourceSem.Outcome.Agrees capture.1.graph capture.1.call.model s.binding ∧\n"
ELIGIBLE = "    CertifiedRun.continuationFree capture.1.program = true ∧\n"
SAFE = "| .closure _ => SourceSem.Safe capture.1.graph capture.1.call.model"
HEAD = "theorem sourceReading :\n"
END = ") := by\n"
PROOF = "  exact ⟨verified.eligible,s,by rw [binding,mapped],h,h.agrees,h.source⟩\n"
# Weakenings of the shipped reading. Each still compiles, and each must
# fail as a statement that differs from the reviewed reference.
MUTANTS: dict[str, list[tuple[str, str]]] = {
    "drop_agrees": [(AGREES, ""), ("h,h.agrees,h.source⟩", "h,h.source⟩")],
    "drop_eligible": [(ELIGIBLE, ""), ("⟨verified.eligible,s,", "⟨s,")],
    "or_true": [(HEAD, "theorem sourceReading : True ∨ (\n"), (END, ")" + END),
                (PROOF, PROOF.replace("exact ⟨", "exact Or.inr ⟨"))],
    "false_premise": [(HEAD, "theorem sourceReading : False → (\n"), (END, ")" + END),
                      ("  obtain", "  intro _\n  obtain")],
    "closure_true": [(SAFE, "| .closure _ => True"),
                     ("h.agrees,h.source⟩", "h.agrees,by have := h.source; revert this; "
                      "split <;> intro x <;> first | trivial | exact x⟩")],
}
REFERENCE = "statement differs from the reviewed reference"


def mutants(lane: sa.Lane, base: Path, out: Path) -> None:
    """Every weakening of the reading compiles and is refused."""
    shipped = (base / "B0V1Reading.lean").read_text()
    for name, edits in MUTANTS.items():
        work = out / f"mutant_{name}"
        shutil.copytree(base, work, ignore=shutil.ignore_patterns(
            "B0V1Reading.*", "Audit.lean", "inventory.txt", "unneeded.txt"))
        text = shipped
        for old, new in edits:
            require(text.count(old) == 1, f"mutant {name}: {old!r} not found once")
            text = text.replace(old, new)
        (work / "B0V1Reading.lean").write_text(text)
        lane.run(work, "B0V1Reading.lean", module=True)
        shutil.copyfile(base / "Audit.lean", work / "Audit.lean")
        # Lane.run keeps only the end of a failure, and the reference finding
        # comes first, so read the whole output here.
        proc = subprocess.run([sys.executable, "-B", str(lane.runner), "--lean-path",
                               f"{work}:{lane.path}", str(lane.lean), "-j1", "-M16384",
                               "-DwarningAsError=true", "Audit.lean"],
                              cwd=work, capture_output=True)
        refused = proc.returncode != 0 and REFERENCE in proc.stdout.decode(errors="replace")
        print(f"{'ok  ' if refused else 'BAD '} mutant {name}", flush=True)
        require(refused, f"mutant {name} was not refused as a statement change")


def audit(runner: Path, build: Path, out: Path, strict: bool) -> dict[str, Path]:
    checker = build / "install/checker"
    require(runner.name == "lane_lean.py" and (checker / "manifest.json").is_file(), "arguments")
    require(not out.exists(), f"{out} exists")
    if strict:
        sa.check_manifest(checker)
    out.mkdir(parents=True)
    lane = sa.Lane(runner, checker / "modules", out / "audit")
    sa.build_audit(lane, out / "audit", False)
    for module in (LEDGER, POLICY):
        shutil.copyfile(module, out / "audit" / module.name)
        lane.run(out / "audit", module.name, module=True)
    works = {}
    for case in CASES:
        run = custody(build, case)
        work = works[case.name] = out / case.name
        shutil.copytree(run, work)
        subjects = sa.subject_modules(lane, work, SUBJECTS)
        leaf = "B0V1Reading\nimport StatementAuditLedgerB0\nimport StatementAllowlistB0"
        text = sa.audit_file(case, leaf, strict, sorted(SPLICED.values()), subjects)
        (work / "Audit.lean").write_text(text)
        lane.run(work, "Audit.lean", module=False)
        print(case.name, "audited", sum(1 for _ in (work / "inventory.txt").open()), "findings",
              flush=True)
    if strict:
        check_obligation_table()
        reviewed = sa.read_obligations(OBLIGATIONS)
        changes = [c for name, w in works.items() for c in sa.obligation_changes(
            name, sa.stated_obligations(name, (w / "inventory.txt").read_text().splitlines()),
            reviewed)]
        require(not changes, "the run states obligations the reviewed table does not pin:\n"
                + "\n".join(changes))
        unneeded = set.intersection(*(set((w / "unneeded.txt").read_text().split("\n")) - {""}
                                      for w in works.values()))
        require(not unneeded, f"policy b0 lists what no case needs: {sorted(unneeded)}")
        mutants(lane, works["b0_safe"], out)
    return works


def inventories(run: Path) -> list[tuple[sa.Case, list[str]]]:
    return [(c, (run / c.name / "inventory.txt").read_text().splitlines()) for c in CASES]


def write_obligations(run: Path) -> None:
    """Rewrite the b0 obligation table and print every change. Review the diff."""
    reviewed = sa.read_obligations(OBLIGATIONS) if OBLIGATIONS.exists() else {}
    lines = ["# case\tendpoint\tkey\tdigest\tsha256 of the whole print\tleaf. Rewritten only by "
             "b0_statement_audit.py --obligations; review every change."]
    changes = []
    for case, rows in inventories(run):
        stated = sa.stated_obligations(case.name, rows)
        changes += sa.obligation_changes(case.name, stated, reviewed)
        lines += ["\t".join([*k, *v]) for k, v in stated.items()]
    OBLIGATIONS.write_text("\n".join(lines) + "\n")
    print(f"{len(lines) - 1} obligations, {len(changes)} changed", flush=True)
    for change in changes:
        print(change, flush=True)


def classify(case: str, kind: str, key: str, used: set[int]) -> str | None:
    for i, (rule_kind, pattern, discharge) in enumerate(RULES):
        if rule_kind == kind and re.search(pattern, key):
            used.add(i)
            tag, _, why = discharge.partition(":")
            return f".{tag}" + (f" {json.dumps(why)}" if why else "")
    return None


def write_ledger(run: Path) -> None:
    """Regenerate the b0 ledger from one inventory run. Review the diff."""
    reviewed = sa.read_obligations(OBLIGATIONS)
    lines, missing, changes, used = [], [], [], set()
    for case, rows in inventories(run):
        lines.append(f"def {case.name} : List Entry := [")
        changes += sa.obligation_changes(case.name, sa.stated_obligations(case.name, rows), reviewed)
        for row in rows:
            endpoint, kind, key, digest, _ = row.split("\t", 4)
            discharge = OBLIGATION if kind == "obligation" else classify(case.name, kind, key, used)
            if discharge is None:
                missing.append(f"{case.name}: {endpoint} {kind} {key}")
                continue
            lines.append(f"  ⟨`{endpoint}, .{kind}, {json.dumps(key, ensure_ascii=False)}, "
                         f"\"{digest}\", {discharge}⟩,")
        if lines[-1].endswith(","):
            lines[-1] = lines[-1][:-1]
        lines.append("]\n")
    require(not missing, "unclassified findings:\n" + "\n".join(missing))
    require(not changes, "obligations the reviewed table does not pin:\n" + "\n".join(changes))
    dead = [RULES[i][1] for i in range(len(RULES)) if i not in used]
    require(not dead, "rules that match no finding:\n" + "\n".join(dead))
    head = LEDGER.read_text().split("-- generated\n", 1)[0]
    LEDGER.write_text(head + "-- generated\n" + "\n".join(lines)
                      + "end F0029.StatementAudit.Ledger\n")


def check_obligation_table() -> None:
    """The ledger's obligation rows are exactly the reviewed table's."""
    blocks = dict(re.findall(r"^def (\w+) : List Entry := \[(.*?)^\]", LEDGER.read_text(),
                             re.M | re.S))
    require(set(blocks) == {c.name for c in CASES}, "b0 ledger cases differ")
    rows = {(case, ep, json.loads(key), digest) for case, block in blocks.items()
            for ep, key, digest in sa.OBLIGATION_ROW.findall(block)}
    table = {(c, e, k, d) for (c, e, k), (d, _, _) in sa.read_obligations(OBLIGATIONS).items()}
    require(rows == table, "b0 ledger obligations differ from b0_obligations.tsv")


def main() -> None:
    if sys.argv[1] == "--obligations":
        write_obligations(Path(sys.argv[2]))
    elif sys.argv[1] == "--ledger":
        write_ledger(Path(sys.argv[2]))
    else:
        strict = sys.argv[1] != "--inventory"
        runner, build, out = (Path(a) for a in sys.argv[1 if strict else 2:])
        audit(runner, build, out, strict)
        print("B0 STATEMENT AUDIT PASS" if strict else "B0 INVENTORY WRITTEN", flush=True)


if __name__ == "__main__":
    main()
