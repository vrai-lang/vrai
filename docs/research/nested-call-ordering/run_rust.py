"""Run each fixture under the Rust engine and print one TSV row each.

usage: run_rust.py SPOCK_BINARY   (run from this directory)
"""
import json
import subprocess
import sys
from pathlib import Path

binary = sys.argv[1]
print("spec\texit\tkind\tcause\tdetail\tline:column\tgenerated\tdistinct\ttrace")
for spec in sorted(Path(".").glob("*.spock")):
    run = subprocess.run(
        [binary, "check", "--json", "--no-config", "--workers", "1",
         "--ignore-expect", "--no-cache", spec.name],
        stdout=subprocess.PIPE, text=True,
    )
    report = json.loads(run.stdout)
    outcome = report["outcome"]
    loc = outcome.get("location")
    trace = " ".join(
        f"{step['action'] or 'init'}:{step['state']['n']}" for step in report.get("trace", [])
    )
    print("\t".join(map(str, (
        spec.name, run.returncode, outcome["kind"], outcome.get("cause", "-"),
        outcome.get("message", outcome.get("name", "-")),
        f"{loc['line']}:{loc['column']}" if loc else "-",
        report["generated"], report["distinct"], trace,
    ))))
