"""Experimental F0030 precondition receipt. No state verdict, grade or registration."""
import argparse
from contextlib import redirect_stdout
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parents[2]
ROOT = HERE.parents[6]
BIN = ROOT / "spock/target/gate/spock"
OBSERVER = BIN.parent / "examples/stateful_assumption"
FLAGS = ["--experimental-source-certificate", "--experimental-allow-projection"]
STATEMENT = "StatefulAssumptionStatementV11"
PROFILE = ["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"]

sys.path[:0] = [str(FRONTEND / "cli"), str(FRONTEND / "v11")]
import check as cli
import p1
import pins


def require(condition: bool, why: str) -> None:
    if not condition:
        raise ValueError(why)


def unique(pairs: list) -> dict:
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def decode(data: bytes) -> dict:
    obj = json.loads(data, object_pairs_hook=unique)
    require(isinstance(obj, dict), "expected a record")
    return obj


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()


def request(observed: dict) -> str:
    # The installed finite request for a stateful assumption stop has no
    # engine certificate, trace, or hint. Compare to its actual logged hash.
    raw = dict(graph=observed["graph"], model=observed["model"], consent=True,
               limit=10000, hint=None, engine=None)
    return sha256(encode(raw)).hexdigest()


def compile_lean(lean: Path, lib: Path, job: Path, path: Path) -> None:
    shutil.copyfile(path, job / path.name)
    log = job / (path.stem + ".log")
    try:
        cli.compile_module(lean, lib, job, path.stem)
    finally:
        if log.exists():
            print(log.read_text(errors="replace"), file=sys.stderr, flush=True)


class Checker:
    def __init__(self, work: Path):
        self.lean = cli.compiler()
        self.lib = cli.library(self.lean)
        self.work = work
        # Check the inherited closures against the actual compiler inputs.
        pins.digests()
        (work / "lib").symlink_to(self.lib, target_is_directory=True)
        (work / "src").symlink_to(self.lib, target_is_directory=True)
        for goal in ("AssumeStatementV11", "GradeStatementV11"):
            manifest = p1.LISTS[goal]
            cli.pinned(goal, manifest)
            p1.check(p1.STATEMENTS / manifest, p1.found(work, goal), False)
        self.extra = work / "extra"
        self.extra.mkdir()
        for path in (FRONTEND / "v11/V11Refuse.lean", FRONTEND / f"statement_v11/{STATEMENT}.lean"):
            print(path.name, sha256(path.read_bytes()).hexdigest(), flush=True, file=sys.stderr)
            compile_lean(self.lean, self.lib, self.extra, path)

    def prove(self, job: Path, observed: dict) -> bool:
        for path in self.extra.glob("*.olean*"):
            shutil.copyfile(path, job / path.name)
        stage(job, observed)
        compile_lean(self.lean, self.lib, job, HERE / "StatefulProof.lean")
        require(not (job / "audited.json").exists(), "premature receipt")
        return not (job / "declined").exists()

    def audit(self, job: Path, observed: dict) -> dict:
        # Reconstitute every input independently of the completed proof.
        stage(job, observed)
        compile_lean(self.lean, self.lib, job, HERE / "StatefulAudit.lean")
        return decode((job / "audited.json").read_bytes())

    def run(self, root: Path, entry: str, model: str) -> 'Result':
        with TemporaryDirectory(dir=self.work) as tmp:
            job = Path(tmp)
            observed = observe(root, entry, model)
            raw, code, attempts = installed(root, entry, model, job)
            receipt = None
            if (observed["failure"] is not None and code == 15
                    and raw["result"]["status"] == "unverified" and self.prove(job, observed)):
                audited = self.audit(job, observed)
                receipt = agree(observed, raw, code, attempts, audited)
            return Result(observed, raw, code, attempts, receipt)


def stage(job: Path, observed: dict) -> None:
    (job / "graph.json").write_bytes(encode(observed["graph"]))
    (job / "model").write_text(observed["model"])
    (job / "request").write_text(request(observed))


def observe(root: Path, entry: str, model: str) -> dict:
    data = subprocess.check_output([OBSERVER, entry, model], cwd=root, timeout=120)
    observed = decode(data)
    require(observed["model"] == model and observed["graph"]["entry"] == entry, "selection drift")
    return observed


def installed(root: Path, entry: str, model: str, job: Path) -> tuple[dict, int, list[dict]]:
    costs = job / "attempts.jsonl"
    costs.touch(exist_ok=False)
    run = subprocess.run([BIN, "check", entry, "--model", model, *FLAGS], cwd=root, stdout=subprocess.PIPE,
                         env=dict(os.environ, SPOCK_SOURCE_COSTS=str(costs)), timeout=2400)
    attempts = [decode(line) for line in costs.read_bytes().splitlines()]
    print(entry, model, run.returncode, run.stdout.decode(), costs.read_text(), file=sys.stderr, flush=True)
    return decode(run.stdout), run.returncode, attempts


def agree(observed: dict, raw: dict, code: int, attempts: list[dict], audited: dict) -> dict:
    """Compare the fresh proof with the ordinary typed outcome and installed request."""
    model, digest = observed["model"], request(observed)
    index, position = audited["index"], audited["position"]
    names = observed["names"]
    require(type(index) is int and 0 <= index < len(names), "missing assumption")
    require(type(position) is int and position >= 0, "bad setting position")
    require(isinstance(observed["failure"], str) and observed["failure"] == names[index],
            "ordinary outcome disagrees with proved occurrence")
    entries = audited["assumptions"]
    require(len(entries) == len(names), "different assumption lists")
    for j, (name, item) in enumerate(zip(names, entries)):
        require(type(item["function"]) is int and item["function"] >= 0, "bad function")
        require(encode(item) == encode(dict(position=position, index=j, name=name, function=item["function"])),
                "ordered IR list disagrees with proof")
    receipt = dict(statement=STATEMENT + ".Claim", model=model, request=digest, assumptions=entries,
                   position=position, index=index, name=names[index])
    require(encode(audited) == encode(receipt), "proof does not answer request")
    reason = f"unsupported source: stop: assumption {index} is false"
    why = raw["result"].get("reason")
    expected = dict(experimental=True, unsigned=True, profile=PROFILE, model=model,
                    result=dict(status="unverified", reason=why, scope=dict(constraints=[], omitted=[], pending=[])))
    require(code == 15 and encode(raw) == encode(expected), "unexpected state result")
    require(isinstance(why, str) and (why == reason or why.startswith(reason + " (on the finite route); by the proposer: ")),
            "unexpected reader refusal")
    require(bool(attempts) and attempts[-1]["reason"] == reason, "missing reader stop")
    for a in attempts:
        require(not any(word in a["reason"] for word in ("resource limit", "resource timeout", "reached its limit",
                                                          "interrupted", "exhausted", "out of memory")),
                "installed budget exhausted")
        require(a["request"] == digest and a["model"] == model and a["status"] == "unverified"
                and a["statement"] == "-", "different installed request or result")
    return receipt


@dataclass(frozen=True)
class Result:
    observed: dict
    raw: dict
    code: int
    attempts: list[dict]
    receipt: dict | None

    def verify(self, supplied: dict) -> None:
        # Only compare against a fresh kernel audit. An internally consistent
        # packet (even with an updated digest) cannot establish its own slot.
        require(self.receipt is not None and encode(supplied) == encode(self.receipt), "receipt mismatch")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry")
    parser.add_argument("model")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, redirect_stdout(sys.stderr):
        checked = Checker(Path(tmp)).run(Path.cwd(), args.entry, args.model)
    if args.verify:
        checked.verify(decode(args.verify.read_bytes()))
    if checked.receipt is None:
        raise SystemExit("no supplemental receipt")
    print(encode(checked.receipt).decode())


if __name__ == "__main__":
    main()
