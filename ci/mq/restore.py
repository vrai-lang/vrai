"""Read one explicitly pinned experimental artifact. No shared cache, lookup prefix or write."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import time
import zipfile

from seed import sha, stage

REPO = "vrai-lang/vrai"
BRANCH = "codex/mq-opt-2"
PIN = Path(__file__).with_name("trial.json")


def check(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def authorize(pin: dict, run: dict, jobs: list[dict], artifact: dict) -> None:
    check(run["id"] == pin["run"] and run["head_sha"] == pin["sha"]
          and run["run_attempt"] == pin["attempt"] and run["head_branch"] == BRANCH
          and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO
          and run["path"] == ".github/workflows/mq-seed.yml" and run["event"] == "push"
          and run["status"] == "completed" and run["conclusion"] == "success", "unauthorized producer")
    check(any(job["name"] == "seed" and job["run_id"] == pin["run"]
              and job["run_attempt"] == pin["attempt"] and job["head_sha"] == pin["sha"]
              and job["conclusion"] == "success" for job in jobs), "missing producer job")
    check(artifact["id"] == pin["artifact"] and not artifact["expired"]
          and artifact["name"] == f"experimental-objects-{pin['attempt']}"
          and artifact["workflow_run"]["id"] == pin["run"]
          and artifact["workflow_run"]["head_sha"] == pin["sha"]
          and artifact["digest"] == "sha256:" + pin["digest"], "foreign or expired bundle")


def api(path: str) -> dict:
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{path}"]))


def fetch(temp: Path, pin: dict, control: bool) -> None:
    started = time.monotonic()
    run = f"runs/{pin['run']}"
    artifact = f"artifacts/{pin['artifact']}"
    metadata = api(run), api(run + "/jobs")["jobs"], api(artifact)
    authorize(pin, *metadata)
    validated = time.monotonic()
    if control:
        rejected("unauthorized producer", authorize, pin, dict(metadata[0], head_branch="other"), *metadata[1:])
        other = api("runs/" + os.environ["GITHUB_RUN_ID"])
        rejected("unauthorized producer", authorize, pin, other, *metadata[1:])
        miss_start = time.monotonic()
        absent = api(run + "/artifacts?name=experimental-objects-missing")
        check(absent["total_count"] == 0 and not absent["artifacts"], "expected empty lookup")
        print(f"Miss: no objects, cold remains authoritative. Lookup {time.monotonic() - miss_start:.3f}s")
    path = temp / "seed.zip"
    start = time.monotonic()
    with path.open("xb") as out:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/{artifact}/zip"], stdout=out, check=True)
    stats = {"lookup_s": validated - started, "transfer_s": time.monotonic() - start, "bytes": path.stat().st_size}
    print(stats)
    (temp / "transfer.json").write_text(json.dumps(stats))


def rejected(reason: str, operation, *args) -> None:
    try:
        operation(*args)
    except ValueError as error:
        if str(error) == reason:
            print("Rejected:", reason)
            return
        raise
    raise AssertionError(f"control accepted: {reason}")


def match(manifest: dict, pin: dict, inputs: dict) -> None:
    check(manifest["producer"] == {
        "GITHUB_REPOSITORY": REPO, "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_SHA": pin["sha"],
        "GITHUB_RUN_ID": str(pin["run"]), "GITHUB_RUN_ATTEMPT": str(pin["attempt"]),
    }, "wrong producer session")
    check(manifest["inputs"] == inputs, "changed checker inputs")


def validate(folder: Path, hashes: dict[str, str]) -> None:
    for name, digest in hashes.items():
        path = folder / name
        check(path.is_file() and not path.is_symlink() and sha(path) == digest, "stale object")


def restore(path: Path, pin: dict, inputs: dict, edges: dict, folder: Path) -> dict:
    check(sha(path) == pin["digest"], "archive digest mismatch")
    names = {name.replace(".", "/") + ".olean" for name in edges}
    check(len(names) == 297 and all(not Path(name).is_absolute() and ".." not in Path(name).parts
                                   for name in names), "invalid staged module set")
    with zipfile.ZipFile(path) as archive:
        expected = {"manifest.json", *("modules/" + name for name in names)}
        check(len(archive.infolist()) == len(expected) and set(archive.namelist()) == expected,
              "unexpected bundle inventory")
        for item in archive.infolist():
            check(stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG), "indirect bundle entry")
        manifest = json.loads(archive.read("manifest.json"))
        match(manifest, pin, inputs)
        check(set(manifest["objects"]) == names, "wrong object inventory")
        folder.mkdir()
        for name in names:
            target = folder / name
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(archive.read("modules/" + name))
    validate(folder, manifest["objects"])
    return manifest


if __name__ == "__main__":
    stage.require(os.environ["RUNNER_ENVIRONMENT"] == "github-hosted" and
                  os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH, "wrong experiment runner")
    fetch(Path(os.environ["RUNNER_TEMP"]), json.loads(PIN.read_bytes()), os.environ["MODE"] == "controls")
