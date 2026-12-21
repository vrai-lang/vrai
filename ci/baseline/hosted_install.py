"""One cold B3 build, with an independent digest channel to every hosted job."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

from hosted_plan import cohorts, plan
from inventory import ROOT, canonical, git, require, sha256
from run import run_one
from strict_run import installation

B3 = ROOT / "formal/experimental/f0029/b3.just"


def hosted() -> None:
    require(sys.platform == "linux" and os.getenv("GITHUB_ACTIONS") == "true" and
            os.getenv("RUNNER_ENVIRONMENT") == "github-hosted" and os.getenv("RUNNER_OS") == "Linux",
            "fresh execution requires GitHub-hosted Linux")


def session() -> dict:
    hosted()
    revision = git("rev-parse", "HEAD").decode().strip()
    require(revision == os.environ["GITHUB_SHA"] and not git("diff", "--name-only", "HEAD"),
            "checkout differs from the workflow revision")
    return {"revision": revision, "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"]}


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def lean_binary() -> Path:
    version = (ROOT / "formal/TypedTLA/lean-toolchain").read_text().strip()
    return Path(subprocess.check_output(["elan", "which", "lean"], text=True,
                                       env=dict(os.environ, ELAN_TOOLCHAIN=version)).strip()).resolve(strict=True)


def verify(root: Path, revision: str, lean: Path) -> dict:
    checker = root / "checker"
    for path in root.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "indirect installation input")
    require({p.name for p in root.iterdir()} == {"checker", "spock", "surface_ast_dump", "build.txt", "seal"},
            "installation file set changed")
    require(all(os.access(root / name, os.X_OK) for name in ("spock", "surface_ast_dump")),
            "missing executable mode")
    receipt = installation(root)
    require(receipt["built_from"] == revision, "wrong installation revision")
    manifest = json.loads((checker / "manifest.json").read_bytes())
    python = Path(sys.executable).resolve()
    require(manifest["python"] == str(python) and (checker / "tools").read_text().strip() == str(lean),
            "checker tool paths changed")
    hashes = {str(p.relative_to(checker)): digest(p) for p in checker.rglob("*")
              if p.is_file() and p != checker / "manifest.json"}
    hashes.update({str(lean): digest(lean), str(python): digest(python)})
    require(hashes == manifest["hashes"], "checker file set or digest changed")
    return dict(receipt, sources=(checker / "sources.sha256").read_text().strip(),
                lean=hashes[str(lean)], python=hashes[str(python)])


def pack(root: Path, archive: Path) -> None:
    # Private transit only. Preserve executability and the sealed tool paths.
    with tarfile.open(archive, "x") as tar:
        for path in sorted(root.rglob("*")):
            if path.is_file():
                info = tarfile.TarInfo(path.relative_to(root).as_posix())
                info.mode = 0o755 if os.access(path, os.X_OK) else 0o644
                info.size = path.stat().st_size
                with path.open("rb") as stream:
                    tar.addfile(info, stream)


def unpack(archive: Path, root: Path, expected: str) -> None:
    require(digest(archive) == expected, "installation archive digest mismatch")
    root.mkdir(mode=0o700)
    with tarfile.open(archive, "r:") as tar:
        require(all(item.isfile() for item in tar), "unexpected installation archive member")
        tar.extractall(root, filter="data")


def build(work: Path, count: int) -> None:
    context = session()
    layout = plan(cohorts(), count)
    work.mkdir(mode=0o700)
    code, timeout, wall, peak = run_one(["just", "-f", str(B3), "b3-install", str(work / "cold")],
                                        105 * 60, work, "build")
    require(code == 0 and not timeout, f"cold b3-install failed, exit {code}, timeout {timeout}")
    root = work / "cold/install"
    # Stock B3 records the compiler, lock and reviewed sources. Bind their bytes
    # to the exact checkout before the first invocation of the installed CLI.
    build_txt = root / "build.txt"
    build_txt.write_bytes((context["revision"] + "\n").encode() + build_txt.read_bytes())
    identity = verify(root, context["revision"], lean_binary())
    archive = work / "install.tar"
    pack(root, archive)
    record = canonical({"session": context, "installation": identity, "archive": digest(archive),
                        "cold": {"wall_s": round(wall, 3), "peak_bytes": peak}, "plan": layout})
    (work / "receipt.json").write_bytes(record)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as outputs:
        print("receipt=" + sha256(record), file=outputs)
        print("matrix=" + json.dumps(list(range(count))), file=outputs)


def receipt(path: Path, expected: str) -> dict:
    raw = path.read_bytes()
    require(sha256(raw) == expected, "receipt differs from build job output")
    record = json.loads(raw)
    require(record["session"] == session(), "stale workflow revision, run or attempt")
    require(record["plan"] == plan(cohorts(), len(record["plan"]["shards"])), "different shard plan")
    return record


if __name__ == "__main__":
    hosted()
    if sys.argv[1] == "build":
        build(Path(os.environ["RUNNER_TEMP"]) / "strict", int(os.environ["SHARDS"]))
    else:
        require(sys.argv[1] == "guard", "unknown operation")
