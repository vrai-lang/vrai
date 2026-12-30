"""Experimental F0030 diagnostics. Only the native recipes judge fresh evidence.

Keep the three packets intact and the original past.fair pins separate. The
manifest binds the collection bytes, never the timings or request hashes of
a second fair run. No matrix registration, scoring or historical joins.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
SUPPLEMENTAL = Path("ci/language_coverage/supplemental")
sys.path.insert(0, str(ROOT / SUPPLEMENTAL.parent))
from cases import BIN, DUMPS
from decl_evidence import PROFILE
from inventory import require

PINS = "fair_past.pins.json"
MANIFEST = "manifest.json"


@dataclass(frozen=True)
class Producer:
    folder: str
    diagnostic: str
    source: str
    models: tuple[str, str]
    tools: tuple[str, ...]

    @property
    def packet(self) -> str:
        return self.folder + ".json"


EMPTY = Producer("empty_grade", "expect.empty_init", "ci/language_pairs/last/expectations.spock",
                 ("empty_ok", "empty_bad"), (BIN, *DUMPS, "lean"))
FAIR = Producer("fair_past", "past.fair", "ci/language_pairs/first/history.spock",
                ("history_ok", "history_bad"), ("spock", "surface_ast_dump", "lean"))
STATE = Producer("precondition", "setting.assumptions", "ci/language_pairs/last/assumptions.spock",
                 ("admitted_ok", "admitted_bad"),
                 (BIN, DUMPS[1], "spock/target/gate/examples/stateful_assumption", "lean",
                  "formal/experimental/f0/frontend/v11/controls/stateful_assumption_claim/driver.py",
                  "ci/language_pairs/stateful_assumptions/check.py", "ci/test_fragment.py",
                  *(str(SUPPLEMENTAL / "precondition" / name)
                    for name in ("collect.py", "justfile", "test_collect.py"))))
PRODUCERS = (EMPTY, FAIR, STATE)


def encode(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n").encode()


def read(path: Path) -> bytes:
    require(path.is_file() and not path.is_symlink(), f"missing or indirect {path.name}")
    return path.read_bytes()


def decode(raw: bytes) -> dict:
    def unique(pairs: list) -> dict:
        record = dict(pairs)
        require(len(record) == len(pairs), "duplicate JSON key")
        return record

    value = json.loads(raw, object_pairs_hook=unique)
    require(isinstance(value, dict), "expected JSON object")
    encode(value)  # Reject non-finite numbers, including overflowing exponents.
    return value


def digest(value: str) -> bool:
    return isinstance(value, str) and bool(re.fullmatch("[0-9a-f]{64}", value)) and value != "0" * 64


def checkout(root: Path, revision: str) -> str:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=root, text=True).strip()

    require(re.fullmatch("[0-9a-f]{40}", revision) and revision != "0" * 40, "expected full revision")
    require(Path(git("rev-parse", "--show-toplevel")).resolve() == root, "wrong checkout")
    require(git("rev-parse", "--verify", "HEAD") == revision, "wrong revision")
    require(not git("status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none"),
            "dirty checkout")
    # Fail before the first build if the common head lacks a producer.
    git("ls-files", "--error-unmatch", "--", *(str(SUPPLEMENTAL / p.folder / "justfile") for p in PRODUCERS))
    return git("rev-parse", "--verify", "HEAD^{tree}")


def empty_request(model: str, calls: dict) -> str:
    bad = model == "empty_bad"
    raw, graded = calls["raw"], calls["graded"]
    require(encode([raw, graded]) == encode([calls["raw_second"], calls["graded_first"]]),
            "order changed raw or graded result")
    proof = graded["answer"]["test_grade"]
    expected = dict(kind="empty_init", name=None)
    grade = dict(position=2, expected=expected, actual=expected if bad else dict(kind="ok", name=None),
                 matched=bad, setting=None, occurrence=None)
    request = proof["request"]
    require(encode(proof) == encode(dict(statement="GradeStatementV11.Claim", request=request,
                                         slot=None, grade=grade)), "wrong empty grade")
    code = 15 if bad else 0
    result = raw["answer"]["result"]
    require("test_grade" not in raw["answer"] and raw["answer"]["model"] == model
            and result["status"] == ("unverified" if bad else "verified-projected")
            and ("receipt" not in result if bad else result["receipt"]["request"] == request)
            and encode([raw["code"], graded["code"], graded["answer"]])
            == encode([code, code, dict(raw["answer"], test_grade=proof)]), "grade changed raw verdict")
    return request


def state_request(model: str, case: dict, files: dict) -> str:
    code, report = case["installed"]
    result, request = report["result"], case["request"]
    require(case["files"] == files and report["model"] == model, "wrong state input")
    if model == "admitted_ok":
        require(encode([code, result["status"], result["receipt"]["request"]])
                == encode([0, "verified-full", request]), "wrong positive state result")
    else:
        require(encode([code, result["status"]]) == encode([15, "unverified"])
                and result.keys() == {"status", "scope", "reason"} and "test_grade" not in report,
                "precondition is not a state verdict")
        proof = case["precondition"]
        occurrence = dict(position=1, index=0, name="positive")
        require(encode(case["occurrences"]) == encode([occurrence])
                and encode({k: proof[k] for k in occurrence}) == encode(occurrence)
                and encode([{k: item[k] for k in occurrence} for item in proof["assumptions"]]) == encode([occurrence])
                and proof["statement"] == "StatefulAssumptionStatementV11.Claim"
                and proof["model"] == model and proof["request"] == request, "wrong precondition occurrence")
    return request


def describe(root: Path, revision: str, tree: str, output: Path, producer: Producer) -> dict:
    raw = read(output / producer.packet)
    packet = decode(raw)
    files = {producer.source: sha256(read(root / producer.source)).hexdigest()}
    outputs = {producer.packet: sha256(raw).hexdigest()}
    tools, profile = packet["tools"], packet["profile"]
    require(packet["revision"] == revision, "crossed revision")
    require(profile == (["experimental-ghost-carriers"] if producer == FAIR else PROFILE)
            and tools.keys() == set(producer.tools) and all(map(digest, tools.values())), "wrong profile or tools")
    if producer == STATE:
        require(packet["id"] == producer.diagnostic and packet["diagnostic"] == "precondition"
                and packet["tree"] == tree and packet["entry"] == producer.source, "wrong precondition input")
        sides = packet["cases"]
    else:
        require(packet["diagnostic"] == producer.diagnostic and packet["source"] == producer.source
                and packet["sha256"] == files[producer.source] and packet["imports"] == {}, "wrong pair input")
        sides = packet["sides"]
    require(sides.keys() == set(producer.models), "expected both sides")
    requests = {}
    for model, side in sides.items():
        if producer == EMPTY:
            request = empty_request(model, side)
        elif producer == STATE:
            request = state_request(model, side, files)
        else:
            report = side["installed"]["report"]
            receipt = report["result"]["receipt"]
            request = receipt["request"]
            require(report["model"] == receipt["model"] == side["attempt"]["model"] == model
                    and side["attempt"]["request"] == request, "wrong fair audit")
        require(digest(request), "invalid request")
        requests[model] = request
    if producer == FAIR:
        pins = read(output / PINS)
        require(encode(decode(pins)) == encode(dict(revision=revision, sha256=outputs[producer.packet],
                                                   tools=tools, requests=requests)), "stale fair pins")
        outputs[PINS] = sha256(pins).hexdigest()
    return dict(profile=profile, tools=tools, inputs=files, outputs=outputs, requests=requests)


def manifest(root: Path, revision: str, tree: str, output: Path, saved: bool) -> bytes:
    names = {PINS, *(p.packet for p in PRODUCERS)}
    if saved:
        names.add(MANIFEST)
    require({p.name for p in output.iterdir()} == names, "incomplete or unexpected output")
    records = {p.diagnostic: describe(root, revision, tree, output, p) for p in PRODUCERS}
    require(len(records) == 3, "expected three distinct producers")
    requests = {r for record in records.values() for r in record["requests"].values()}
    require(len(requests) == 6, "reused request across sides")
    return encode(dict(revision=revision, tree=tree, producers=records))


def run(root: Path, revision: str, output: Path, expected: str | None = None) -> str:
    """Only publish a manifest after all six sides pass fresh native verification."""
    root, output = root.resolve(), output.resolve()
    require(not output.is_relative_to(root), "keep output outside source")
    tree = checkout(root, revision)
    saved = expected is not None
    path = output / MANIFEST
    if saved:
        original = read(path)
        require(sha256(original).hexdigest() == expected, "wrong manifest digest")
        require(manifest(root, revision, tree, output, True) == original, "manifest differs")
    else:
        output.mkdir(mode=0o700)
    checked = {}
    for producer in PRODUCERS:
        recipe = SUPPLEMENTAL / producer.folder / "justfile"
        command = ["just", "-f", str(recipe)]
        packet = output / producer.packet
        pins = [str(output / PINS)] if producer == FAIR else []
        if not saved:
            with packet.open("xb") as stream:
                subprocess.run([*command, "collect", revision, *pins], cwd=root, stdout=stream, check=True)
        checked[producer.diagnostic] = describe(root, revision, tree, output, producer)
        # Use each build immediately. Native fair verification compares stable
        # decisions across new requests, the other two compare exact evidence.
        subprocess.run([*command, "verify", revision, str(packet), *pins], cwd=root, stdout=sys.stderr, check=True)
        require(checkout(root, revision) == tree, "changed source")
    data = manifest(root, revision, tree, output, saved)
    require(data == encode(dict(revision=revision, tree=tree, producers=checked)), "evidence changed during checks")
    if saved:
        require(read(path) == data == original, "changed manifest")
    else:
        with path.open("xb") as stream:
            stream.write(data)
    return sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_subparsers(required=True)
    for mode in ("collect", "verify"):
        command = modes.add_parser(mode)
        command.add_argument("revision")
        command.add_argument("output", type=Path)
        command.add_argument("--commit-hex", default="")
        if mode == "verify":
            command.add_argument("digest")
    args = parser.parse_args()
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    output = args.output.resolve()
    require(not output.is_relative_to(ROOT), "keep output outside source")
    with TemporaryDirectory() as tmp:
        root = ROOT
        if args.commit_hex:
            # STATEPAIR owns indexed-archive recovery. Its native recipes take
            # only revision (and packet for verify), never the commit object.
            destination = Path(tmp).resolve() / "src"
            require(not destination.is_relative_to(ROOT), "scratch inside source")
            helper = SUPPLEMENTAL / STATE.folder / "collect.py"
            prepared = subprocess.run([sys.executable, "-B", str(helper), args.revision,
                                       "--prepare", str(destination), args.commit_hex],
                                      cwd=ROOT, stdout=subprocess.PIPE, text=True)
            # Avoid logging the original commit object in a CalledProcessError.
            require(prepared.returncode == 0 and prepared.stdout.strip(), "checkout preparation failed")
            root = Path(prepared.stdout.strip()).resolve()
            require(root in (ROOT, destination), "unexpected prepared checkout")
        print(run(root, args.revision, output, getattr(args, "digest", None)))


if __name__ == "__main__":
    main()
