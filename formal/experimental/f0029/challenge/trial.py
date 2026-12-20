"""Capture once, then score the retained bytes separately. No strategy inputs."""

from pathlib import Path
import shutil
import sys

from blind import command, invoke, save, sha
from blind_evidence import Snapshot, observe
from challenge.freeze import verify
from driver import decode, digest, encode, require
from driver_report import report_for


def inputs(model: str, carrier: str, safe: str, safe_hash: str,
           mutant: str, mutant_hash: str) -> list[dict]:
    require(model and carrier, "missing model or carrier")
    require(safe_hash != mutant_hash, "the two sources must differ")
    cases = []
    for role, filename, expected in [("safe", safe, safe_hash), ("mutant", mutant, mutant_hash)]:
        path = Path(filename)
        require(path.resolve(strict=True) == path and path.suffix == ".spock", "expected a canonical Spock file")
        require(sha(expected) and digest(path.read_bytes()) == expected, f"{role} seal mismatch")
        case = dict(id=role, entry=path.name, model=model, files={path.name: expected},
                    directory=str(path.parent))
        if role == "safe":
            case["carrier"] = carrier
        cases.append(case)
    return cases


def capture(manifest: Path, expected: str, *args: str) -> None:
    installation, _ = verify(manifest, expected)
    cases = inputs(*args)
    # The installation path is pinned. Even a partially completed run spends
    # this directory. There is no output argument, resume mode or overwrite.
    root = installation.parent / "challenge576-first"
    root.mkdir(mode=0o700)
    print(root, flush=True)
    save(root / "inputs.json", encode(dict(manifest=expected, cases=cases)))
    records = []
    for case in cases:
        verify(manifest, expected)
        require(inputs(*args) == cases, "changed inputs")
        require(all(shutil.disk_usage(d).free >= 14 * 1024**3 for d in (Path.cwd(), root)),
                "need 14 GiB free")
        work = root / case["id"]
        work.mkdir(mode=0o700)
        source = Path(case["directory"])
        require(save(work / case["entry"], (source / case["entry"]).read_bytes())
                == case["files"][case["entry"]], "source changed before capture")
        record = invoke(command(installation, source, case), source, work)
        save(work / "record.json", encode(record))
        print(case["id"], record, flush=True)
        records.append(record)
        require(inputs(*args) == cases, "changed inputs during invocation")
    seal = save(root / "capture.json", encode(dict(manifest=expected, cases=cases, runs=records)))
    print("First-result SHA-256", seal, flush=True)
    verify(manifest, expected)


def same_requests(subject: dict, model: str, surface: dict) -> None:
    item, = [i["Model"] for i in surface["files"][0]["ast"]["items"]
             if "Model" in i and i["Model"]["name"]["text"] == model]
    domain, = [e["Atoms"] for e in item["entries"] if "Atoms" in e]
    labels = [a["text"] for a in domain["atoms"]]
    settings = {e["Set"]["key"]["text"]: e["Set"]["value"]["kind"]
                for e in item["entries"] if "Set" in e}
    goals = [[part["text"] for part in ref["kind"]["Path"]["segments"]]
             for ref in settings["invariants"]["Seq"]]
    require(model == subject["selection"] and domain["ty"]["text"] == subject["carrier"]
            and labels == [subject["stem"] + str(i + 1) for i in range(subject["anchor"])]
            and settings.get("deadlock", {"Bool": True})["Bool"] == subject["deadlock"]
            and goals == subject["invariants"] and goals, "mutant changes the anchor or requests")


def score(manifest: Path, expected: str, seal: str, destination: str) -> None:
    installation, tools = verify(manifest, expected)
    root = installation.parent / "challenge576-first"
    raw = (root / "capture.json").read_bytes()
    require(digest(raw) == seal, "changed capture")
    index = decode(raw)
    cases = index["cases"]
    require(index["manifest"] == expected and [c["id"] for c in cases] == ["safe", "mutant"],
            "unexpected capture order or installation")
    out = Path(destination).resolve()
    require(not out.is_relative_to(root), "keep the capture read-only")
    out.mkdir(mode=0o700)
    rows = []
    for case, record in zip(cases, index["runs"], strict=True):
        work = root / case["id"]
        files = {case["entry"]: (work / case["entry"]).read_bytes()}
        stdout = (work / "stdout").read_bytes()
        require(record["command"] == command(installation, Path(case["directory"]), case)
                and record == decode((work / "record.json").read_bytes())
                and record["stdout"] == digest(stdout) and record["stderr"] == digest((work / "stderr").read_bytes())
                and case["files"] == {k: digest(v) for k, v in files.items()}, "changed trial artifacts")
        result, packet = observe(installation, tools, case, Snapshot(record, files, stdout))
        save(out / (case["id"] + ".json"), encode(result))
        if packet is not None:
            save(out / (case["id"] + ".packet.json"), packet)
        print(case["id"], result, flush=True)
        rows.append(report_for(stdout, record["exit"], case["entry"], case["model"], "auto"))
    family, mutant = rows
    require(family["exit"] == 0 and family["strategy"] == "parametric"
            and family["selection_reason"] == "positive atom family", "no automatic family proof")
    require(mutant["exit"] == 1 and mutant["strategy"] == "finite"
            and mutant["selection_reason"] == "fixed instance", "no automatic anchor violation")
    require(all(len(row["attempts"]) == 1 for row in rows), "unexpected fallback")
    same_requests(family["artifact"]["subject"], cases[1]["model"], mutant["artifact"]["surface"])
    failure = mutant["artifact"]["evidence"]["failure"]
    trace = failure["trace"]
    require(mutant["evidence"]["conclusion"]["status"] == "violation"
            and "invariant" in failure["reason"] and len(trace) >= 2 and trace[0] != trace[-1],
            "expected a reached user invariant violation")
    print("Structural proof and reachable violation verified. Check the sealed author answers separately.")


if __name__ == "__main__":
    action, pins, sha256, *arguments = sys.argv[1:]
    if action == "capture":
        capture(Path(pins), sha256, *arguments)
    elif action == "score":
        score(Path(pins), sha256, *arguments)
    else:
        raise SystemExit("expected capture or score")
