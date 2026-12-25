"""What runs under strace: the tools of a job, and one request from its source to its record. `record.py` starts it.

    python3 -B make.py tools TOOLS LEAN
    python3 -B make.py request TOOLS LEAN PLACE PATH.spock::model

A request gets no other input: its source is named from the root of the repository, and PLACE does not exist yet. The record
states what happened. Whether that is enough is for `verify.py` to say.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
from audit import FORM, SYM, Unread, audited, propose  # noqa: E402

ROOT = HERE.parents[5]
PYTHON = [sys.executable, "-B", "-s"]
RUST = "1.100.1"


def tools(out: Path, lean: Path) -> None:
    """Everything that a request runs and that is not Lean itself, from the sources of this commit."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(out / "target"))
    subprocess.run(["cargo", f"+{RUST}", "build", "-q", "--locked", "--offline", "--release", "-p", "spock_types", "--example",
                    "surface_ast_dump"], cwd=ROOT / "spock", check=True, env=env)
    shutil.copy(out / "target/release/examples/surface_ast_dump", out / "surface_ast_dump")
    subprocess.run([*PYTHON, SYM / "build.py", out / "build", lean], check=True)
    subprocess.run([*PYTHON, SYM / "auto/native.py", out / "build", out / "native", lean], check=True)


def graph_of(dump: Path, entry: str) -> bytes:
    """The graph of a source with all that it imports. It is dumped from the root of the repository, so its digest is the one
    that `census/files.tsv` pins. A source that does not load is said in the graph and not by the exit code."""
    done = subprocess.run([dump, entry], cwd=ROOT, capture_output=True, stdin=subprocess.DEVNULL, timeout=90)
    lines = done.stdout.splitlines()
    if done.returncode or len(lines) != 1 or "error" in json.loads(lines[0]):
        raise SystemExit(f"{entry} does not load: {(done.stderr + done.stdout).decode()[:300]}")
    return lines[0]


def sealed(place: Path, *leave: str) -> str:
    """One digest for all files of a directory, with their names."""
    h = hashlib.sha256()
    for path in sorted(place.rglob("*")):
        name = path.relative_to(place).as_posix()
        if name.split("/")[0] in leave:
            continue
        if path.is_symlink():
            raise ValueError(f"a link: {path}")
        if path.is_file():
            h.update(f"{name}\0{hashlib.sha256(path.read_bytes()).hexdigest()}\0".encode())
    return h.hexdigest()


def proof_of(place: Path, model: str) -> Path:
    return place / "run/proof" / f"request_{model}"


def request(at: Path, lean: Path, place: Path, item: str) -> None:
    entry, _, model = item.rpartition("::")
    place.mkdir()
    (place / "tmp").mkdir()
    graph = graph_of(at / "surface_ast_dump", entry)
    paths = propose.setting([str(at / "build"), str(place), str(lean), str(at / "surface_ast_dump"), str(at / "native")])
    receipt = propose.attempt(propose.Request(graph, model), paths, "run")
    # From here on nothing below `run` changes, and the record says so.
    seal = sealed(place / "run")
    (place / "receipt.json").write_text(json.dumps(receipt))
    if receipt["outcome"] != "safe":
        return
    options = json.loads((place / "run/proposal.json").read_text())["options"]
    try:
        found = audited(at / "build", lean, proof_of(place, model), place / "audit", graph, model, options)
    except Unread as e:
        (place / "unread").write_text(f"{e}\n")
        return
    record: dict[str, Any] = dict(
        commit=os.environ["GITHUB_SHA"], run_id=os.environ["GITHUB_RUN_ID"], run_attempt=os.environ["GITHUB_RUN_ATTEMPT"],
        receipts=propose.prove["asked_trust"]().mode, entry=entry, model=model, graph_sha256=hashlib.sha256(graph).hexdigest(),
        policy_sha256=propose.DIGEST, outcome=receipt["outcome"], scope=found.scope, constraints=found.constraints,
        pinned=receipt["pinned"], audit_passed=found.audit_passed, proof_sha256=seal)
    record[FORM] = found.form_general
    (place / "origin.json").write_text(json.dumps(record, indent=1) + "\n")


def main() -> None:
    what, at, lean, *rest = sys.argv[1:]
    if what == "tools":
        tools(Path(at), Path(lean))
    elif what == "request":
        request(Path(at), Path(lean), Path(rest[0]), rest[1])
    else:
        raise SystemExit(f"unknown command {what}")


if __name__ == "__main__":
    main()
