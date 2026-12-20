"""Mutation probes of the ledger's own checks (#536).

Each mutant disables one check in a scratch copy, and the tests must then fail. A check no
test depends on would let a corruption through, so a surviving mutant fails this run.
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent

MUTANTS = [
    ("dropped: missing set ignored", "ledger.py", "    missing = sorted(set(expected) - set(seen))", "    missing = []"),
    ("duplicated: repeat count ignored", "ledger.py", "        if n > 1:", "        if n > 99:"),
    ("filtered: whole-group test off", "ledger.py", "n == by_kind[k]}", "n > by_kind[k]}"),
    ("filtered: unregistered family accepted", "ledger.py", "if fam is None or d.family is not o.kind or", "if False and"),
    ("anchor: totals unchecked", "ledger.py", "    if dict(totals) != anchor.kinds:", "    if False:"),
    ("anchor: digest unchecked", "ledger.py", "    if inv.digest() != anchor.inventory_sha256 or inv.revision != anchor.revision:", "    if False:"),
    ("foreign: unknown key accepted", "ledger.py", "        if key not in expected:", "        if False:"),
    ("stale: source digest unchecked", "ledger.py", "if (o.revision, o.source_sha256) != (want.revision, want.source_sha256):", "if False:"),
    ("join: contradicting row accepted", "ledger.py", "    require(outcome not in REFUTING,", "    require(True or outcome not in REFUTING,"),
    ("join: certified refusal accepted", "ledger.py", "        require(outcome.value not in CERTIFYING,", "        require(True or outcome.value not in CERTIFYING,"),
    ("classifier: out-of-scope kind admitted", "ledger.py", "        require(not site.in_scope, f\"{identity.key}: the classifier admits", "        require(True, f\"{identity.key}: the classifier admits"),
    ("classifier: model missing from output", "ledger.py", "    require(keys == set(sites),", "    require(True,"),
    ("temporal: 41 across 33 unchecked", "temporal.py", "    require((len(translator), len(models)) ==", "    require(True or (len(translator), len(models)) =="),
    ("temporal: lost occurrence", "temporal.py", "    require(not lost,", "    require(True,"),
    ("join: element count guard", "ledger.py", "    if len(mine) != same:", "    if False:"),
    ("check: header comparison", "ledger.py", "    if head != header(inv, entries):", "    if False:"),
    ("check: certified with no retained verdict", "ledger.py",
     "    elif d.cls is Class.CERTIFIED and (d.retained_outcome is None or d.retained_verdict is None):", "    elif False:"),
    ("check: finite-only class on another kind", "ledger.py", "    elif o.kind not in FINITE:", "    elif False:"),
    ("join: violation certifies every request", "ledger.py", "    if row.failing_request == key:", "    if True:"),
    ("classifier: refused with no failing site", "ledger.py", "    require(first is None or refusals,", "    require(True,"),
    ("join: row checked against out-of-scope kinds", "ledger.py",
     "        retained(identity, occ, row, False)\n        if kind_refused", "        if kind_refused"),
    ("classifier: repeated model accepted", "ledger.py", "        require(key not in found,", "        require(True,"),
    ("check: dispositions not recomputed", "ledger.py", "    if sites is not None and not found:", "    if False:"),
    ("evidence: any request refusal counts", "ledger.py", 'f"key={kind.value}" in r.detail.split(";")', "True"),
    ("evidence: any frame counts as the base", "ledger.py", '"key=base" in r.detail.split(";")', "True"),
    ("evidence: base-inherited test", "ledger.py", "s.origin != identity.model", "s.origin == identity.model"),
    ("evidence: inherited half dropped", "ledger.py", "require(inherited(identity, occ.kind) and base_refused(site),", "require(base_refused(site),"),
    ("evidence: base refusal half dropped", "ledger.py", "require(inherited(identity, occ.kind) and base_refused(site),", "require(inherited(identity, occ.kind),"),
    ("temporal: extra diagnostic", "temporal.py", "    require(not extra,", "    require(True,"),
    ("temporal: family requirement", "temporal.py", "require(e.disposition.family is Kind.PROPERTIES,", "require(True,"),
    ("temporal: per-occurrence rows", "temporal.py", "    require(rows == build(entries, history),", "    require(True,"),
    ("report: admitted identities", "report.py", "sum(s.in_scope for s in sites.values())", "sum(not s.in_scope for s in sites.values())"),
    ("report: first refusals", "report.py", "for s in sites.values() if s.first)", "for s in sites.values() if s.first and s.first.kind.value != 'request')"),
    ("report: inheritance", "report.py", "sum(1 for i in inv.identities if i.base_chain)", "sum(1 for i in inv.identities if not i.base_chain)"),
    ("report: constant initializers", "report.py", "if r.kind is RefusalKind.CONST_VALUE:", "if r.kind is RefusalKind.BOUNDS:"),
]


def main() -> int:
    survivors = []
    for name, file, old, new in MUTANTS:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(HERE.parent, root / "ci", ignore=shutil.ignore_patterns("__pycache__", "mutants.py"))
            shutil.copytree(HERE.parents[1] / "research/translation-gaps", root / "research/translation-gaps")
            shutil.copytree(HERE.parents[1] / "formal/experimental/scope", root / "formal/experimental/scope",
                            ignore=shutil.ignore_patterns("fixtures"))
            target = root / "ci/refusal_ledger" / file
            text = target.read_text()
            if text.count(old) != 1:
                survivors.append(f"{name}: anchor not found once")
                continue
            target.write_text(text.replace(old, new))
            done = subprocess.run([sys.executable, "-B", "-m", "unittest", "test_ledger"], cwd=root / "ci/refusal_ledger",
                                  capture_output=True, text=True)
            if done.returncode == 0:
                survivors.append(f"{name}: tests still pass")
            else:
                print(f"red  {name}", flush=True)
    if survivors:
        print("\n".join(survivors), file=sys.stderr)
        return 1
    print(f"all {len(MUTANTS)} mutants red")
    return 0


if __name__ == "__main__":
    sys.exit(main())
