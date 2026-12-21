"""Hosted experimental warm installation, isolated from the stock cold recipe."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from restore import PIN, check, match, rejected, restore, validate
from seed import ROOT, inputs, objects, runtime, sha, stage

sys.path.insert(0, str(ROOT / "ci/baseline"))
from hosted_install import hosted, lean_binary, pack, session, verify
from hosted_plan import cohorts, plan
from inventory import canonical, sha256
from run import run_one


def controls(work: Path, manifest: dict, pin: dict, key: dict) -> None:
    # Change a library in a disposable copy. Never execute the altered toolchain.
    lean = stage.toolchain()
    copy = work / "toolchain"
    shutil.copytree(lean.parents[1], copy, symlinks=True)
    library = copy / "lib/lean/Init.olean"
    check(library.is_file() and not library.is_symlink(), "missing toolchain control input")
    library.write_bytes(b"changed")
    altered = runtime(copy / "bin/lean")["sysroot"]
    check(altered != key["runtime"]["sysroot"], "altered library invisible to key")
    changed = dict(key, runtime=dict(key["runtime"], sysroot=altered))
    rejected("changed checker inputs", match, manifest, pin, changed)
    print("Rejected changed toolchain")
    source = next((work / "src").rglob("*.lean"))
    source.write_bytes(source.read_bytes() + b"\n-- altered source\n")
    try:
        stage.reviewed(work)
    except ValueError as error:
        check(str(error).startswith("reviewed consumer sources differ:"), "unexpected source control failure")
        print("Rejected changed source")
    else:
        raise AssertionError("altered source accepted")
    path = work / "modules" / next(iter(manifest["objects"]))
    path.write_bytes(b"stale")
    rejected("stale object", validate, work / "modules", manifest["objects"])


def checker(out: Path, temp: Path, negative: bool) -> None:
    start = monotonic()
    pin = json.loads(PIN.read_bytes())
    lean = stage.toolchain()
    key = inputs(lean)
    out.mkdir(mode=0o700)
    with TemporaryDirectory(dir=out) as folder:
        work = Path(folder)
        edges = stage.sources(work, work)
        staged = monotonic()
        bundle = restore(temp / "seed.zip", pin, key, edges, work / "modules")
        validated = monotonic()
        stage.reviewed(work)
        if negative:
            controls(work, bundle, pin, key)
            return
        # Recreate the same manifest locally. Only the exact staged .olean set crosses runs.
        dest = out / "checker"
        dest.mkdir()
        for name in stage.CHECKER:
            shutil.copyfile(work / name, dest / name)
        for name in ("modules", "front"):
            shutil.move(work / name, dest / name)
    (dest / "tools").write_text(str(lean) + "\n")
    (dest / "sources.sha256").write_text(stage.PIN + "\n")
    python = Path(sys.executable).resolve()
    hashes = {str(p.relative_to(dest)): sha(p) for p in dest.rglob("*") if p.is_file()}
    hashes.update({str(lean): sha(lean), str(python): sha(python)})
    manifest = dest / "manifest.json"
    manifest.write_text(json.dumps(dict(python=str(python), hashes=hashes), sort_keys=True))
    check(sha(manifest) == bundle["seal"], "rebuilt checker seal differs from producer")
    (out / "seal").write_text(sha(manifest) + "\n")
    metrics = dict(json.loads((temp / "transfer.json").read_bytes()), input_and_toolchain_s=staged-start,
                   archive_and_object_s=validated-staged, reseal_s=monotonic()-validated)
    (temp / "restore.json").write_bytes(canonical(metrics))


def warm(work: Path) -> None:
    context = session()
    count = int(os.environ["SHARDS"])
    layout = plan(cohorts(), count)
    work.mkdir(mode=0o700)
    code, timeout, wall, peak = run_one(["just", "-f", str(Path(__file__).with_name("justfile")),
                                        "warm-install", str(work / "warm")], 105 * 60, work, "build")
    if code or timeout:
        print((work / "build.stderr").read_text()[-1500:], file=sys.stderr)
        raise ValueError("experimental installation failed")
    root = work / "warm/install"
    record = root / "build.txt"
    record.write_bytes((context["revision"] + "\n").encode() + record.read_bytes())
    identity = verify(root, context["revision"], lean_binary())
    archive = work / "install.tar"
    pack(root, archive)
    metrics = json.loads((work.parent / "restore.json").read_bytes())
    data = canonical({"session": context, "installation": identity, "archive": sha(archive),
                      "warm": dict(metrics, wall_s=wall, peak_bytes=peak), "plan": layout})
    (work / "receipt.json").write_bytes(data)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print("receipt=" + sha256(data), file=stream)
        print("matrix=" + json.dumps(list(range(count))), file=stream)


def inventory(work: Path, mode: str) -> None:
    root = work / mode / "install"
    record = json.loads((work / "receipt.json").read_bytes())
    check(mode in record and record["session"] == session(), "wrong installation arm")
    check(verify(root, record["session"]["revision"], lean_binary()) == record["installation"],
          "installation changed before object inventory")
    data = canonical(objects(root / "checker/modules"))
    (work / "objects.json").write_bytes(data)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print("objects=" + sha256(data), file=stream)
    print(mode, record[mode], "objects", sha256(data), "pins", record["installation"]["pins"])


if __name__ == "__main__":
    hosted()
    temp = Path(os.environ["RUNNER_TEMP"])
    mode = os.environ["MODE"]
    check(os.environ["GITHUB_REF"] == "refs/heads/codex/mq-opt-2", "branch-only experiment")
    if sys.argv[1] == "inventory":
        inventory(temp / "strict", mode)
    elif sys.argv[1] == "warm" and mode == "warm":
        warm(temp / "strict")
    elif sys.argv[1] == "checker" and mode in {"warm", "controls"}:
        checker(Path(sys.argv[2]), temp, mode == "controls")
    else:
        raise ValueError("unknown experimental operation")
