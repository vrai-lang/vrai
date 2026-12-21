"""Build only the experimental Lean object bundle. Never publish a usable installation."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
B3 = ROOT / "formal/experimental/f0029"
sys.path.insert(0, str(B3))
import rust_search_stage as stage


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def runtime(lean: Path) -> dict:
    root = lean.parents[1]
    files = {}
    for path in sorted(root.rglob("*")):
        if path.is_file():
            files[str(path.relative_to(root))] = sha(path)
    return {"lean": str(lean), "sysroot": hashlib.sha256(json.dumps(files).encode()).hexdigest(),
            "python": str(Path(sys.executable).resolve()), "interpreter": sha(Path(sys.executable)),
            "image": os.environ["ImageOS"], "version": os.environ["ImageVersion"],
            "arch": os.environ["RUNNER_ARCH"]}


def inputs(lean: Path) -> dict:
    tree = subprocess.check_output([
        "git", "--no-replace-objects", "ls-tree", "-rz", "HEAD", "--", "formal", ".gitattributes",
        "ci/mq/seed.py", "ci/baseline/justfile", ".github/workflows/mq-seed.yml",
    ], cwd=ROOT)
    return {"schema": 1, "tree": hashlib.sha256(tree).hexdigest(), "sources": stage.PIN,
            "runtime": runtime(lean)}


def objects(folder: Path) -> dict[str, str]:
    found = {}
    for path in folder.rglob("*"):
        stage.require(not path.is_symlink(), "indirect object")
        if not path.is_dir():
            stage.require(path.is_file() and path.suffix == ".olean", "unexpected object")
            found[path.relative_to(folder).as_posix()] = sha(path)
    stage.require(len(found) == 297, "incomplete object inventory")
    return found


def produce(temp: Path) -> None:
    start = monotonic()
    install = temp / "seed-install"
    stage.install(install)
    built = monotonic()
    out = temp / "mq-seed"
    out.mkdir()
    shutil.move(install / "checker/modules", out / "modules")
    manifest = {"inputs": inputs(stage.toolchain()), "objects": objects(out / "modules"),
                "producer": {name: os.environ[name] for name in
                             ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")},
                "seal": (install / "seal").read_text().strip()}
    (out / "manifest.json").write_text(json.dumps(manifest, sort_keys=True))
    print(f"Seed checker {built - start:.3f}s, inventory {monotonic() - built:.3f}s, seal {manifest['seal']}")


if __name__ == "__main__":
    stage.require(os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
                  and os.environ.get("GITHUB_REF") == "refs/heads/codex/mq-opt-2", "wrong experiment runner")
    produce(Path(os.environ["RUNNER_TEMP"]))
