"""Capture once, then score the retained bytes separately. No strategy inputs."""

from pathlib import Path
import shutil
import sys

from blind import command, invoke, save, sha
from blind_evidence import Snapshot, observe
from challenge.freeze import capture_root, verify
from driver import ANCHOR_ENDPOINT, PRODUCTION_ENDPOINT, decode, digest, encode, require
from driver_report import report_for


def source_entry(path: Path) -> str:
    """Match certified_strict::Selection::of for canonical paths without --root."""
    root = next((parent for parent in path.parents if parent.name == "spec"), path.parent)
    return path.relative_to(root).as_posix()


def inputs(model: str, carrier: str, safe: str, safe_hash: str,
           mutant: str, mutant_hash: str) -> list[dict]:
    require(model and carrier, "missing model or carrier")
    require(safe_hash != mutant_hash, "the two sources must differ")
    cases = []
    for role, filename, expected in [("safe", safe, safe_hash), ("mutant", mutant, mutant_hash)]:
        path = Path(filename)
        require(path.resolve(strict=True) == path and path.suffix == ".spock", "expected a canonical Spock file")
        require(source_entry(path) == path.name, "place the submission outside nested spec directories")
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
    # The manifest pins the directory. Even a partially completed run spends
    # this directory. There is no output argument, resume mode or overwrite.
    root = capture_root(manifest)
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


def dimensions(row: dict) -> dict[str, str]:
    """Only after observe. A replay diagnoses one failure at one instance."""
    result = dict(invariant_preservation="unassessed", fault_freedom="unassessed",
                  deadlock_freedom="unassessed", production_correspondence="unassessed")
    if row["exit"] == 150:
        return result
    report = row["evidence"]
    conclusion = report["conclusion"]
    status = conclusion["status"]
    if status in ("safe", "inconclusive"):
        # Global and Local in Pipeline.Safe cover init, step and predicate faults.
        # No partial credit for a successful phase of an incomplete proof.
        verdict = "established" if status == "safe" else "open"
        if report["claims"]:
            result["invariant_preservation"] = verdict
        result["fault_freedom"] = verdict
        if any(r["subject"] == "deadlock" for r in report["mandatory"]):
            result["deadlock_freedom"] = verdict
        if status == "safe" and row["strategy"] == "parametric" and (
                row["verification"][-1]["backing"] == "production"):
            require_production(row)
            result["production_correspondence"] = "established"
    elif status == "violation":
        result["invariant_preservation"] = "refuted"
    elif status == "required_violation":
        failure = conclusion["failure"]
        if failure == "deadlock":
            result["deadlock_freedom"] = "refuted"
        elif failure == "stepFault" or (isinstance(failure, dict) and "predicateFault" in failure):
            result["fault_freedom"] = "refuted"
    return result


def require_production(row: dict) -> None:
    # The artifact requests the family endpoint. The pinned verifier sets
    # production backing only after checking both statements in production.checked.
    phase = row["verification"][-1]
    require(phase["phase"] == "DriverUniversal" and phase.get("backing") == "production"
            and row["artifact"].get("required_endpoint") == PRODUCTION_ENDPOINT,
            "expected production verification of the family and original anchor")


def assess(installation: Path, tools: dict, case: dict, snapshot: Snapshot) -> tuple[dict, dict, bytes | None]:
    result, packet = observe(installation, tools, case, snapshot)
    row = report_for(snapshot.stdout, snapshot.record["exit"], case["entry"], case["model"], "auto")
    if packet is not None:
        surface = decode(packet)["request"]["surface"]
        require(len(surface["files"]) == 1 and surface["models"] == [case["model"]]
                and surface["lowered"] == {case["model"]: None},
                "expected one successfully lowered model without imports")
        if row["exit"] == 0 and row["strategy"] == "parametric":
            same_requests(row["artifact"]["subject"], case["model"], surface)
    result["dimensions"] = dimensions(row)
    if row["exit"] == 0 and row["strategy"] == "parametric":
        result["backing"] = row["verification"][-1]["backing"]
        result["required_endpoint"] = row["artifact"]["required_endpoint"]
        if result["backing"] == "production":
            result["verifier_endpoints"] = [PRODUCTION_ENDPOINT, ANCHOR_ENDPOINT]
    if row["exit"] == 1:
        conclusion = row["evidence"]["conclusion"]
        result["trace_sha256"] = conclusion["trace"]
        if result["status"] == "violation":
            result["violated"] = conclusion["key"]["name"]
    return row, result, packet


def score(manifest: Path, expected: str, seal: str, destination: str) -> None:
    installation, tools = verify(manifest, expected)
    root = capture_root(manifest)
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
        row, result, packet = assess(installation, tools, case, Snapshot(record, files, stdout))
        save(out / (case["id"] + ".json"), encode(result))
        if packet is not None:
            save(out / (case["id"] + ".packet.json"), packet)
        print(case["id"], result, flush=True)
        rows.append(row)
    require_pair(*rows)
    print("Production family and anchor verified with a reached mutant violation. "
          "The custodian must still compare the sealed prediction and distinguishing requirements.")


def require_pair(family: dict, mutant: dict) -> None:
    require(family["exit"] == 0 and family["strategy"] == "parametric"
            and family["selection_reason"] == "positive atom family", "no automatic family proof")
    require_production(family)
    require(mutant["exit"] == 1 and mutant["strategy"] == "finite"
            and mutant["selection_reason"] == "fixed instance", "no automatic anchor violation")
    require(all(len(row["attempts"]) == 1 for row in (family, mutant)), "unexpected fallback")
    subject = family["artifact"]["subject"]
    require(subject["deadlock"] is True and subject["generated"] == 0
            and subject["assumptions"] == [] and subject["inductive"] == []
            and len({tuple(ref) for ref in subject["invariants"]}) >= 2,
            "expected deadlock checking, a user property and a distinct strengthening")
    same_requests(subject, mutant["artifact"]["selection"], mutant["artifact"]["surface"])
    failure = mutant["artifact"]["evidence"]["failure"]
    trace = failure["trace"]
    conclusion = mutant["evidence"]["conclusion"]
    require(conclusion["status"] == "violation" and "invariant" in failure["reason"]
            and conclusion["slot"] == conclusion["key"]["occurrence"]
            and len(trace) >= 2 and trace[0] != trace[-1],
            "expected a reached user invariant violation")


if __name__ == "__main__":
    action, pins, sha256, *arguments = sys.argv[1:]
    if action == "capture":
        capture(Path(pins), sha256, *arguments)
    elif action == "score":
        score(Path(pins), sha256, *arguments)
    else:
        raise SystemExit("expected capture or score")
