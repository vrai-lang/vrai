"""Run each fixture under the Rust engine and print one TSV row each.

usage: run_rust.py SPOCK_BINARY   (run from this directory)

The last two rows are the flat controls from any-error (poszx, zx), which lean_compare.py
requires to agree.
"""
import json
import subprocess
import sys
from pathlib import Path

binary = sys.argv[1]
print("spec\texit\tkind\tcause\tdetail\tline:column\tgenerated\tdistinct\ttrace")
controls = [Path("../any-error") / f"{name}.spock" for name in ("poszx", "zx")]
for spec in [*sorted(Path(".").glob("*.spock")), *controls]:
    run = subprocess.run(
        [binary, "check", "--json", "--no-config", "--workers", "1",
         "--ignore-expect", "--no-cache", spec.name],
        cwd=spec.parent, stdout=subprocess.PIPE, text=True,
    )
    report = json.loads(run.stdout)
    outcome = report["outcome"]
    loc = outcome.get("location")
    trace = " ".join(
        f"{step['action'] or 'init'}:{step['state']['n']}" for step in report.get("trace", [])
    )
    print("\t".join(map(str, (
        spec.as_posix(), run.returncode, outcome["kind"], outcome.get("cause", "-"),
        outcome.get("message", outcome.get("name", "-")),
        f"{loc['line']}:{loc['column']}" if loc else "-",
        report["generated"], report["distinct"], trace,
    ))))
