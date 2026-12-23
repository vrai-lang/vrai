"""Compose two sealed installations without replacing B0's signed Alias dependencies."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys
import subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from structural import replay
from tcommit import provider

# The exact installed profiles at f071d09d8 and 98e70d1ed respectively.
HANDSHAKE = "28e777f9ec26a7fe89759fe834dc3019b0e1027b6d8a89e789dc52f02e513f5c"
QUANTIFIED = "139d3e0b0f94f213f7ec863ba9c5d9d45c3e85c65a676aaf5fe94037cbddbc50"


def profile(source: Path, dest: Path, seal: str) -> dict:
    shutil.copytree(source / "checker", dest, symlinks=True)
    raw = (dest / "manifest.json").read_bytes()
    if sha256(raw).hexdigest() != seal:
        raise ValueError(f"unexpected profile at {source}")
    doc = json.loads(raw)
    expected = {"manifest.json"}
    for name, digest in doc["hashes"].items():
        path = dest / name
        if path.is_symlink() or sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"changed checker input {path}")
        if not Path(name).is_absolute():
            expected.add(name)
    if any(p.is_symlink() for p in dest.rglob("*")) or expected != {
        str(p.relative_to(dest)) for p in dest.rglob("*") if p.is_file()
    }:
        raise ValueError("unexpected checker file set")
    return doc


def stage(handshake: Path, quantified: Path, out: Path) -> None:
    install = out / "install"
    install.mkdir(mode=0o700)
    exporter = install / "surface_ast_dump"
    shutil.copyfile(handshake / exporter.name, exporter)
    if sha256(exporter.read_bytes()).hexdigest() != "daebb151dd475fc02a4af6abcecf0294d576c984215b59ac8b76050266a467ec":
        raise ValueError("unexpected inventory exporter")
    exporter.chmod(0o700)
    root = install / "checker"
    doc = profile(handshake, root, HANDSHAKE)
    home = root / "tcommit"
    home.mkdir()
    lean = Path((root / "tools").read_text().strip())
    replay.stage_modules(quantified / "checker", home, lean, QUANTIFIED)
    replay.sources(home, "TCommitKernel")
    for file in (HERE / "tcommit").glob("*.lean"):
        shutil.copyfile(file, home / file.name)
    for file in ("active.json", "provider.py"):
        shutil.copyfile(HERE / "tcommit" / file, home / file)
    # Pin every input to the statement and the reviewed proof templates.
    for file in [*HERE.glob("Quantified*.lean"), *(HERE / "structural").glob("*.lean"),
                 *(HERE / "tcommit").glob("*.lean"), replay.FRONT / "RustSearchVerify.lean",
                 replay.FRONT / "FamilyRecursion.lean", replay.FRONT / "RustSearchEdges.lean",
                 Path(replay.__file__)]:
        old = subprocess.check_output(["git", "show",
                                      f"{provider.SIGNED}:{file.relative_to(HERE.parents[2])}"],
                                     cwd=HERE)
        new = file.read_bytes()
        if file.name == "TCommitAudit.lean":
            old, new = (x.split(b"  let policy ", 1)[0] for x in (old, new))
        replay.require(new == old, f"outside signed tcommit scope: {file}")
    graph = subprocess.check_output([exporter, "--inventory", replay.SOURCE.name],
                                    cwd=replay.SOURCE.parent)
    replay.require(sha256(graph).hexdigest() ==
                   "94f196b5229223ea636a78c58f06e1fce8488918aaa7d16f4a86f1bb3f5bdd50",
                   "tcommit graph changed")
    (home / "graph.json").write_bytes(graph)
    rows = (out / "quantified/rows.json").read_bytes()
    replay.require(sha256(rows).hexdigest() ==
                   "11e6225d97403714dabc3d6406d857cd9963f39c310076d496fa1c24fff93628",
                   "ordered replay changed")
    (home / "quantified").mkdir()
    (home / "quantified/rows.json").write_bytes(rows)
    (home / "emissions.json").write_text(json.dumps(json.loads(rows)[2], separators=(",", ":")))
    for file in home.rglob("*"):
        if file.is_file():
            doc["hashes"][str(file.relative_to(root))] = replay.digest(file)
    raw = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()
    (root / "manifest.json").write_bytes(raw)
    seal = sha256(raw).hexdigest()
    (install / "seal").write_text(seal + "\n")
    (install / "build.txt").write_text(
        f"handshake {HANDSHAKE}\ntcommit {provider.SIGNED}\nquantified {QUANTIFIED}\nchecker {seal}\n")
    print("unified seal", seal)


if __name__ == "__main__":
    stage(*(Path(p).resolve() for p in sys.argv[1:]))
