"""G3 blind capture and separate post-run disclosure."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from cohort_induction import installed_tools
from cohort_sources import git
from blind_evidence import matches, observe
from driver import VERSION, decode, digest, encode, require


def sha(s: str) -> bool:
    return isinstance(s, str) and bool(re.fullmatch("[0-9a-f]{64}", s))


def name(s: str) -> bool:
    return isinstance(s, str) and bool(re.fullmatch("[a-zA-Z_][a-zA-Z_0-9-]*", s))


def path_ok(s: str) -> bool:
    return bool(re.fullmatch(r"(?:[a-zA-Z0-9_][a-zA-Z_0-9-]*/)*[a-zA-Z0-9_][a-zA-Z_0-9-]*\.spock", s))


def public(raw: bytes, expected: str) -> dict:
    require(digest(raw) == expected, "changed public manifest")
    suite = decode(raw)
    require(set(suite) == {"track", "author", "freeze_sha256", "answers_sha256", "cases"}
            and sha(suite["answers_sha256"]) and sha(suite["freeze_sha256"])
            and isinstance(suite["author"], str) and suite["author"].strip(), "invalid commitment")
    track, cases = suite["track"], suite["cases"]
    require(track in ("finite", "inductive", "parametric") and isinstance(cases, list)
            and (len(cases) == 10 if track == "finite" else len(cases) >= 2), "wrong track or count")
    ids, selections = set(), set()
    for case in cases:
        keys = {"id", "model", "entry", "files"}
        if track == "parametric":
            keys.add("carrier")
            require(name(case.get("carrier")), "missing family carrier")
        require(set(case) == keys and re.fullmatch("[a-zA-Z0-9_][a-zA-Z_0-9-]*", case["id"])
                and name(case["model"]), "invalid case")
        files, entry = case["files"], case["entry"]
        require(isinstance(files, dict) and entry in files and "/" not in entry
                and len({p.casefold() for p in files}) == len(files)
                and all(path_ok(p) and sha(h) for p, h in files.items()), "invalid source paths or hashes")
        key = (files[entry], case["model"])
        require(case["id"].casefold() not in ids and key not in selections, "duplicate selection")
        ids.add(case["id"].casefold())
        selections.add(key)
    return suite


def sources(folder: Path, case: dict) -> dict[str, bytes]:
    files = {}
    for rel, expected in case["files"].items():
        path = folder / rel
        require(path.resolve() == path and path.is_file(), f"missing or linked source {path}")
        raw = path.read_bytes()
        require(digest(raw) == expected, f"source hash mismatch {path}")
        files[rel] = raw
    return files


def save(path: Path, raw: bytes) -> str:
    with path.open("xb") as stream:
        stream.write(raw)
    return digest(raw)


def harness_digest() -> str:
    directory = Path(__file__).resolve().parent
    names = ("blind.py", "blind_evidence.py", "blind_review.py", "cohort.py", "cohort_sources.py",
             "cohort_induction.py", "cohort_packet.py", "driver.py", "driver_report.py",
             "justfile", "../../TypedTLA/lean-toolchain")
    return digest(encode({name: digest((directory / name).read_bytes()) for name in names}))


def freeze(installation: Path, revision: str, destination: Path) -> str:
    require(re.fullmatch("[0-9a-f]{40}", revision), "use a full driver revision")
    stem = "formal/experimental/f0029/"
    directory = installation / "proof-only"
    for file in [directory / "driver.py", *directory.glob("*.lean")]:
        require(file.read_bytes() == git("show", f"{revision}:{stem}{file.name}"),
                f"installed template differs from driver revision: {file.name}")
    lock = dict(protocol="G3/1", revision=revision, toolchain=VERSION, harness=harness_digest(),
                tools=installed_tools(installation), states=1024, memory_mib=16384,
                threads=1, retry_window_ms=120000, verification_reserve_ms=60000,
                rejection=digest(Path(__file__).with_name("FiniteReject.lean").read_bytes()))
    return save(destination, encode(lock))


def check_lock(installation: Path, lock: bytes, suite: dict) -> dict:
    require(digest(lock) == suite["freeze_sha256"], "changed installation commitment")
    expected = decode(lock)
    require(expected["protocol"] == "G3/1" and expected["toolchain"] == VERSION
            and expected["harness"] == harness_digest()
            and expected["states"] == 1024 and expected["memory_mib"] == 16384 and expected["threads"] == 1
            and expected["retry_window_ms"] == 120000 and expected["verification_reserve_ms"] == 60000
            and expected["tools"] == installed_tools(installation)
            and expected["rejection"] == digest(Path(__file__).with_name("FiniteReject.lean").read_bytes()),
            "installation drift")
    return expected


def command(installation: Path, source: Path, case: dict) -> list[str]:
    args = [str(installation / "spock"), "check", str(source / case["entry"]),
            "--model", case["model"], "--experimental-certify"]
    if "carrier" in case:
        args.extend(["--family", case["carrier"]])
    return args


def invoke(args: list[str], source: Path, work: Path) -> dict:
    start = time.monotonic_ns()
    stdout, stderr = work / "stdout", work / "stderr"
    with stdout.open("xb") as out, stderr.open("xb") as err:
        try:
            with subprocess.Popen(args, cwd=source, stdout=out, stderr=err) as child:
                _, status, usage = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(status)
            code = child.returncode
            peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        except OSError as exc:
            err.write(str(exc).encode())
            code, peak = -1, 0
    return dict(command=args, exit=code, wall_ns=time.monotonic_ns() - start, peak_bytes=peak,
                stdout=digest(stdout.read_bytes()), stderr=digest(stderr.read_bytes()))


def capture(installation: Path, bundle: Path, commitment: str, out: Path) -> str:
    # No answer path. Preflight the entire suite before a single model invocation.
    raw = (bundle / "inputs.json").read_bytes()
    suite = public(raw, commitment)
    lock = (bundle / "freeze.json").read_bytes()
    check_lock(installation, lock, suite)
    snapshots = [sources(bundle / c["id"], c) for c in suite["cases"]]
    out.mkdir(mode=0o700)
    save(out / "inputs.json", raw)
    save(out / "freeze.json", lock)
    runs = []
    for case, snapshot in zip(suite["cases"], snapshots, strict=True):
        work = out / "cases" / case["id"]
        source = work / "source"
        source.mkdir(parents=True)
        for rel, body in snapshot.items():
            path = source / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            save(path, body)
        record = invoke(command(installation, source, case), source, work)
        require(sources(source, case) == snapshot, "source changed during run")
        print(case["id"], record["exit"], record["wall_ns"] / 1e9, record["peak_bytes"], flush=True)
        runs.append(dict(id=case["id"], **record))
    check_lock(installation, lock, suite)
    return save(out / "capture.json", encode(dict(inputs_sha256=commitment, runs=runs)))


def disclose(suite: dict, key: bytes) -> list[dict]:
    require(digest(key) == suite["answers_sha256"], "changed answer commitment")
    rows = decode(key)
    require(isinstance(rows, list) and len(rows) == len(suite["cases"]), "wrong answer count")
    coverage, verdicts = set(), set()
    for case, row in zip(suite["cases"], rows, strict=True):
        fields = {"id", "verdict", "invariants"}
        goals, verdict = row["invariants"], row["verdict"]
        require(case["id"] == row["id"] and isinstance(goals, list)
                and all(isinstance(g, str) and g for g in goals), "wrong answer order or goals")
        if suite["track"] == "finite":
            fields.add("features")
            require(isinstance(row["features"], list), "expected feature list")
            coverage.update(row["features"])
            require(verdict in ("safe", "violation", "required_violation"), "expected finite answer")
            if verdict == "violation":
                fields.add("occurrence")
                require(type(row["occurrence"]) is int and 0 <= row["occurrence"] < len(goals),
                        "missing or invalid invariant occurrence")
            if verdict == "required_violation":
                fields.add("failure")
                failure = row["failure"]
                require(failure in ("stepFault", "generated", "deadlock") or
                        (isinstance(failure, dict) and set(failure) == {"predicateFault"}
                         and set(failure["predicateFault"]) == {"slot"}
                         and type(failure["predicateFault"]["slot"]) is int
                         and failure["predicateFault"]["slot"] >= 0), "invalid fault diagnosis")
        else:
            require(goals and verdict in ("safe", "inconclusive"), "expected induction answer")
            if verdict == "inconclusive":
                fields.add("phase")
                stages = (("initialization", "InductionBase", "InductionSafety", "InductionAdvance")
                          if suite["track"] == "inductive" else
                          ("initialization", "ParametricBase", "ParametricStep"))
                require(row["phase"] in stages, "expected failing obligation")
        require(set(row) == fields, "unexpected answer fields")
        verdicts.add(verdict)
    if suite["track"] == "finite":
        require(coverage == {"concurrency", "collections", "generics", "multiple_starts",
                             "conversions", "generated"}, "incomplete feature coverage")
        require({"safe", "violation"} <= verdicts, "need safety and an invariant violation")
    else:
        require(verdicts == {"safe", "inconclusive"}, "need proof and failed obligation")
    return rows


def retained(installation: Path, root: Path, seal: str) -> tuple[dict, dict, list[dict]]:
    raw = (root / "capture.json").read_bytes()
    require(digest(raw) == seal, "changed capture index")
    index = decode(raw)
    suite = public((root / "inputs.json").read_bytes(), index["inputs_sha256"])
    lock = check_lock(installation, (root / "freeze.json").read_bytes(), suite)
    runs = index["runs"]
    require(len(runs) == len(suite["cases"]), "incomplete capture")
    for case, run in zip(suite["cases"], runs, strict=True):
        work = root / "cases" / case["id"]
        source = work / "source"
        sources(source, case)
        require(sorted(p.relative_to(source).as_posix() for p in source.rglob("*") if p.is_file())
                == sorted(case["files"]), "unexpected file in source snapshot")
        require(case["id"] == run["id"] and run["command"] == command(installation, source, case)
                and type(run["exit"]) is int and type(run["wall_ns"]) is int and run["wall_ns"] > 0
                and type(run["peak_bytes"]) is int and run["peak_bytes"] >= 0,
                "changed order, invocation or measurements")
        for field in ("stdout", "stderr"):
            require(run[field] == digest((work / field).read_bytes()), f"changed {field}")
    return suite, lock, runs


def score(installation: Path, root: Path, seal: str, answers: Path, out: Path) -> dict:
    suite, lock, runs = retained(installation, root, seal)
    # Only after *all* attempts and source snapshots pass integrity checks.
    key = answers.read_bytes()
    expected = disclose(suite, key)
    out.mkdir(mode=0o700)
    save(out / "answers.json", key)
    data = []
    seen = set()
    for case, run, answer in zip(suite["cases"], runs, expected, strict=True):
        work = root / "cases" / case["id"]
        try:
            row, packet = observe(installation, lock["tools"], work / "source", case, run["exit"],
                                  (work / "stdout").read_bytes())
            if "invocation" in row:
                require(row["invocation"] not in seen, "reused invocation")
                seen.add(row["invocation"])
            if packet is not None:
                save(out / (case["id"] + ".packet.json"), packet)
            correct = matches(row, answer, suite["track"])
        except (ValueError, KeyError, TypeError, IndexError, AttributeError, OverflowError,
                OSError, subprocess.SubprocessError) as exc:
            row = dict(status="invalid_report", reason=str(exc))
            if run["exit"] not in (0, 1, 15, 150):
                row = dict(status="process_failure", reason=f"exit {run['exit']}")
            correct = False
        data.append(dict(run, **row, matches=correct))
        print(case["id"], row["status"], correct, row.get("reason", ""), flush=True)
    check_lock(installation, (root / "freeze.json").read_bytes(), suite)
    totals = dict(capture_sha256=seal, track=suite["track"], author=suite["author"],
                  cases=len(data), matched=sum(r["matches"] for r in data),
                  outcomes=Counter(r["status"] for r in data),
                  wall_seconds=sum(r["wall_ns"] for r in data) / 1e9,
                  peak_bytes=max(r["peak_bytes"] for r in data),
                  artifact_bytes=sum(r.get("artifact_bytes", 0) for r in data),
                  independent_review="required")
    save(out / "results.jsonl", b"".join(encode(row) + b"\n" for row in data))
    save(out / "summary.json", encode(totals))
    return totals


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for action, fields in (("freeze", ["revision", "out"]), ("capture", ["bundle", "sha", "out"]),
                           ("score", ["root", "seal", "answers", "out"]),
                           ("review", ["root", "seal", "out"])):
        child = commands.add_parser(action)
        child.add_argument("installation", type=lambda x: Path(x).resolve())
        for field in fields:
            kind = str if field in ("revision", "seal", "sha") else lambda x: Path(x).resolve()
            child.add_argument(field, type=kind)
    a = parser.parse_args()
    if a.command == "freeze":
        print("freeze_sha256", freeze(a.installation, a.revision, a.out))
    elif a.command == "capture":
        print("capture_sha256", capture(a.installation, a.bundle, a.sha, a.out))
    elif a.command == "score":
        totals = score(a.installation, a.root, a.seal, a.answers, a.out)
        print(json.dumps(totals))
        return int(totals["matched"] != totals["cases"])
    else:
        from blind_review import review
        suite, lock, runs = retained(a.installation, a.root, a.seal)
        review(a.installation, a.root, a.seal, a.out, suite, lock["tools"], runs)
        check_lock(a.installation, (a.root / "freeze.json").read_bytes(), suite)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
