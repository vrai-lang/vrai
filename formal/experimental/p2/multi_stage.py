"""Compose two sealed installations without replacing B0's signed Alias dependencies."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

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
    other = profile(quantified, root / "quantified", QUANTIFIED)
    hashes = doc["hashes"]
    for name, digest in other["hashes"].items():
        if Path(name).is_absolute():
            if hashes.get(name) != digest:
                raise ValueError("different toolchains")
        else:
            hashes["quantified/" + name] = digest
    hashes["quantified/manifest.json"] = QUANTIFIED
    raw = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()
    (root / "manifest.json").write_bytes(raw)
    seal = sha256(raw).hexdigest()
    (install / "seal").write_text(seal + "\n")
    (install / "build.txt").write_text(
        f"handshake {HANDSHAKE}\nquantified {QUANTIFIED}\nchecker {seal}\n")
    print("unified seal", seal)


if __name__ == "__main__":
    stage(*(Path(p).resolve() for p in sys.argv[1:]))
