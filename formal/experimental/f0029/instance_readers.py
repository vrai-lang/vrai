"""Prepare the same production selection check for every retained G2 attempt."""

from __future__ import annotations

from dataclasses import asdict
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from blind_evidence import export, request
from cohort import observe
from cohort_sources import Case, census
from driver import decode, digest, distinct, encode, require


def packet(installation: Path, source: Path, case: Case, raw: bytes, code: int) -> tuple[bytes, dict]:
    # Use one copy of the report, even for cap stops with no artifact.
    status = observe(case, subprocess.CompletedProcess([], code, raw))
    report = json.loads(raw, object_pairs_hook=distinct)
    dump = installation / "proof-only" / "surface_ast_dump"
    tools = report["evidence"]["identity"]["tools"]
    require(tools["exporter"] == digest(dump.read_bytes()), "different surface exporter")
    # Discover imports in the archived tree. Re-export just those files
    # with capture enabled and check resolution edges and source identity.
    run = subprocess.run([dump, source.name], cwd=source.parent, capture_output=True,
                         env=dict(os.environ, VRAI_CAPTURE="1"), check=True)
    files = {f["path"]: (source.parent / f["path"]).read_bytes() for f in decode(run.stdout)["files"]}
    selection = dict(entry=source.name, model=case.model,
                     files={p: digest(data) for p, data in files.items()})
    surface = export(installation, files, selection, status["graph"])
    require(surface == decode(run.stdout), "export depends on files outside the graph")
    q = request(report, surface, selection)
    if code != 15:
        require(report["artifact"]["surface"] == surface, "certificate is for a different input")
    keys = [r["key"]["name"].split("::") for r in q["requests"]]
    require(all(len(k) == 2 for k in keys), "expected direct invariant references")
    inventory = dict(invariants=keys, assumptions=q["assumptions"],
                     constraints="constraints" in q["mandatory"], deadlock="deadlock" in q["mandatory"])
    return encode(surface), inventory


def stage(directory: Path, surface: bytes, model: str, inventory: dict) -> None:
    directory.mkdir()
    (directory / "surface.json").write_bytes(surface)
    (directory / "selection").write_text(model)
    (directory / "inventory.json").write_bytes(encode(inventory))


def prepare(installation: Path, current: Path, pinned: Path, out: Path) -> None:
    jobs: dict[tuple[bytes, str, bytes], str] = {}
    controls: dict[str, str] = {}
    index = []
    for version, capture in (("current", current), ("pinned", pinned)):
        with TemporaryDirectory(dir=out) as folder:
            cases, inventory = census(installation / "proof-only/surface_ast_dump", Path(folder), version)
            retained = decode((capture / "inventory.json").read_bytes())
            require(retained["corpus"] == version and retained["manifest_sha256"] == inventory["manifest_sha256"]
                    and encode(retained["cases"]) == encode([asdict(c) for c in cases]),
                    f"changed {version} cohort or requests")
            rows = (capture / "results.jsonl").read_bytes().splitlines()
            for i, (case, line) in enumerate(zip(cases, rows, strict=True), 1):
                old = json.loads(line, object_pairs_hook=distinct)
                raw = (capture / f"{i:02}.stdout").read_bytes()
                require(digest(raw) == old["stdout_sha256"] and old["entry"] == case.entry
                        and old["model"] == case.model, f"changed report at {version} {i}")
                source = Path(folder) / "spock" / case.entry
                surface, claims = packet(installation, source, case, raw, old["exit"])
                key = (surface, case.model, encode(claims))
                if key not in jobs:
                    job = f"proof-{version}-{i:02}"
                    jobs[key] = job
                    stage(out / job, surface, case.model, claims)
                    for field, value in claims.items():
                        if field not in controls and (value or field == "deadlock"):
                            wrong = value[:-1] if isinstance(value, list) else not value
                            stage(out / f"reject-{field}", surface, case.model, dict(claims, **{field: wrong}))
                            controls[field] = job
                index.append(dict(snapshot=version, number=i, job=jobs[key], entry=case.entry,
                                  model=case.model, inventory=claims, surface_sha256=digest(surface),
                                  stdout_sha256=digest(raw), revision=inventory["source_revision"],
                                  capture_revision=retained["source_revision"]))
    require(set(controls) == {"assumptions", "constraints", "invariants", "deadlock"},
            "incomplete request mutation controls")
    (out / "index.json").write_bytes(encode(dict(cases=index, controls=controls)))
    print(f"Prepared {len(index)} selections, {len(jobs)} distinct inputs and {len(controls)} controls")


if __name__ == "__main__":
    prepare(*(Path(arg) for arg in sys.argv[1:]))
