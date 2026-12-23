"""Seal the reviewed Lean source, its compiled dependencies and the host tools."""
import csv
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

REVISION = "0d7a6075e46e363b41575ab05a563f479bc1e8ef"
ALLOW = "995be470da3b093acc4939e6ee76e8b60be05a6197336dc8c2416e036bf8797b"
SIGNED = [
    ("two_phase_handshake", "mc", "076a3fbc7583c2bfb7171f8a5c5a815425546ef8a9a85ab5980c5f823a2b9cf8"),
    ("hour_clock", "hc", "3358d2e3ef30a5c2c70520fbd3d57f0aa4573dd0e946d1889bbc00c5bf492d55"),
    ("asynch_interface", "three_data", "0860545c2a3bcf392ccd8b9e8700bd90bd6d39fe31ba27c5ede1c2b25c55d00c"),
    ("tcommit", "three_rms", "6f8aef31cd86adc9bae1732993fa0b7aa3d53010e6d60690a249fa10cd9647b6"),
]
# The weak control needs TupleControls and its imports. No previously issued
# proof, quoted packet, audit marker or receipt belongs in the installation.
MODULES = """
Surface/Syntax Surface/Json ScopeIdentity SemObservation SemValue SemFrame SemEval
SemSystem SemCheck SemQuote F0Graph F0Induction F0Input F0Fragment F0Obligations
F0Discharge TupleIR TupleRead TupleProof TupleDischarge TupleMap MapRead MapProof
MapDischarge FieldBoundary TupleClock TupleHandshake TupleControls
""".split()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    out, lane, lean, dump = [Path(p).resolve() for p in sys.argv[1:]]
    python = Path(sys.executable).resolve()
    signed = out / "signed"
    f0 = signed / "formal/experimental/f0"
    base = f0 / "contract"
    version = f0 / "contract-v2"
    root = out / "install/proof-source"
    root.mkdir(parents=True, mode=0o700)
    shutil.copy(dump, root / "ast_dump")
    if digest(base / "statement.modules") != ALLOW:
        raise ValueError("unreviewed statement allowlist")
    shutil.copy(base / "statement.modules", root)
    for name in MODULES:
        path = Path(name + ".olean")
        (root / path).parent.mkdir(exist_ok=True)
        shutil.copy(out / "build/lib" / path, root / path)
    for file in base.glob("*.lean"):
        replacement = version / file.name
        shutil.copy(replacement if replacement.exists() else file, root)
    shutil.copy(f0.parent / "f0029/B0V1Inventory.lean", root)
    for name in ("ProofStatement", "ProofQuote", "B0V1Inventory", "ProofPolicy"):
        subprocess.run([python, "-I", "-B", lane, "--lean-path", root, lean,
                        "-j1", "-M4096", "-s65536", "-DwarningAsError=true",
                        "-o", name + ".olean", "./" + name + ".lean"], cwd=root, check=True)
    with (f0 / "census/files.tsv").open() as f:
        corpus = {r["entry"]: r for r in csv.DictReader(f, delimiter="\t")}
    cases = []
    for stem, model, packet in SIGNED:
        entry = f"spock/specs/{stem}.spock"
        row = corpus[entry]
        if digest(signed / entry) != row["source_sha256"] or packet not in (version / "README.md").read_text():
            raise ValueError(entry)
        cases.append(dict(entry=entry, model=model, source=row["source_sha256"],
                          graph=row["graph_sha256"], packet=packet))
    cases.append(dict(entry="formal/experimental/f0/contract/weak.spock", model="weak",
                      source=digest(base / "weak.spock"), packet=None,
                      graph=hashlib.sha256(subprocess.check_output(
                          [dump, "formal/experimental/f0/contract/weak.spock"],
                          cwd=signed).rstrip(b"\n")).hexdigest()))
    manifest = dict(revision=REVISION, allowlist=ALLOW, cases=cases,
                    python=str(python), lane=str(lane), lean=str(lean),
                    tools={str(p): digest(p) for p in (python, lane, lane.with_name("lean_guard.py"), lean)},
                    files={str(p.relative_to(root)): digest(p) for p in root.rglob("*") if p.is_file()})
    path = root / "manifest.json"
    path.write_text(json.dumps(manifest, sort_keys=True, separators=(",", ":")))
    (out / "seal").write_text(digest(path))
    print("VRAI_PROOF_SOURCE_SEAL=" + digest(path))


if __name__ == "__main__":
    main()
