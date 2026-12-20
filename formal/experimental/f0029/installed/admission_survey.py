"""Run the public development inventory on isolated experimental installations."""
from collections import Counter
import csv
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from blind import command, invoke, save
from blind_evidence import Snapshot, observe
from challenge.freeze import DRIVER, SURVEY, sha
from challenge.survey import reading
from challenge.trial import source_entry
from cohort_induction import installed_tools
from driver import decode, digest, encode, require
from driver_report import report_for
from installed.admission import DEFECTS, GAPS, TABLE, direct_dispatch
from installed.controls import add_broken
from installed.paired import installations, preflight, timed
from installed.reject import require_rejection


def prepare(drivers: Path, baseline: Path, out: Path) -> None:
    """Read the pinned CP8 tools. Change only two files in fresh private copies."""
    require(sha(baseline / "tools.json") ==
            "0b5f00340fc4e27abd1d06e5d9923183787e241a0e2537a5ae50e2f8153e680d",
            "different development installations")
    old = decode((baseline / "tools.json").read_bytes())
    for profile in ("structural", "production"):
        require(old[profile]["revision"] == DRIVER
                and old[profile]["tools"] == installed_tools(drivers / profile),
                f"changed {profile} installation")
        target = out / profile
        shutil.copytree(drivers / profile, target, symlinks=True)
        if profile == "structural":
            shutil.copytree(target, out / "prior", symlinks=True)
        for name in ("DriverProbe.lean", "driver.py"):
            path = target / "proof-only" / name
            require(path.is_file() and not path.is_symlink(), f"unexpected template {path}")
            shutil.copyfile(TABLE.parents[1] / name, path)
    add_broken(out)
    locks = installations(out, original=True)
    save(out / "installations.json", encode(locks))
    save(out / "prior.json", encode(installed_tools(out / "prior")))


def capture(driver: Path, path: Path, work: Path) -> dict:
    preflight()
    entry = source_entry(path)
    case = dict(entry=path.name, model="sample", carrier="Actor")
    data = path.read_bytes()
    record = invoke(command(driver, path.parent, case), path.parent, work)
    save(work / "record.json", encode(record))
    stdout = (work / "stdout").read_bytes()
    require(path.read_bytes() == data and digest(stdout) == record["stdout"]
            and sha(work / "stderr") == record["stderr"], "source or capture changed")
    print(driver.name, path.name, record["exit"], record["wall_ns"] / 1e9, flush=True)
    return report_for(stdout, record["exit"], entry, "sample", "auto")


def row_at(work: Path, path: Path) -> dict:
    record = decode((work / "record.json").read_bytes())
    return report_for((work / "stdout").read_bytes(), record["exit"], source_entry(path), "sample", "auto")


def controls(out: Path, tools: dict) -> None:
    # The canonical filename is part of Rust settings. Reuse the exact input
    # for every control pair. The original installation is never invoked on it.
    root = out / "controls"
    root.mkdir()
    path = out / "global-dispatch/source/global-dispatch.spock"
    refused = row_at(path.parents[1], path)
    require(refused["exit"] == 15 and refused["evidence"]["conclusion"]["reason"] ==
            "production proof capability: " + GAPS["global-dispatch"], "missing production refusal")
    previous = decode((out / "prior.json").read_bytes())
    proofs = []
    for profile, pins in (("prior", previous), ("structural", tools["structural"])):
        preflight()
        row = timed(out / profile, pins, root / profile, path, "sample", "Actor")
        require(row["verification"][-1]["backing"] == "structural"
                and row["evidence"]["identity"]["settings"] == refused["evidence"]["identity"]["settings"],
                "changed structural route or settings")
        proofs.append(encode([row["artifact"], row["evidence"]["conclusion"]]))
    require(proofs[0] == proofs[1], "changed structural certificate subject")

    mixed = root / "mixed.spock"
    save(mixed, direct_dispatch((out / "initial-false/source/initial-false.spock").read_bytes()))
    for profile, expected in (("production", refused), ("structural", row_at(
            out / "initial-false", out / "initial-false/source/initial-false.spock"))):
        work = root / ("mixed-" + profile)
        work.mkdir()
        row = capture(out / profile, mixed, work)
        require(row["exit"] == 15 and len(row["attempts"]) == 1
                and row["evidence"]["identity"]["tools"] == tools[profile]
                and row["evidence"]["conclusion"] == expected["evidence"]["conclusion"],
                f"{profile}: wrong initialization precedence")

    path = out / "reference/source/reference.spock"
    passed = row_at(path.parents[1], path)
    work = root / "broken"
    work.mkdir()
    broken = capture(out / "broken", path, work)
    require_rejection(broken)
    require(passed["verification"][-1]["backing"] == "production"
            and passed["attempts"][0]["settings"] == broken["attempts"][0]["settings"],
            "different negative subject")
    require(installed_tools(out / "broken") == tools["broken"]
            and installed_tools(out / "prior") == previous, "control installation drift")
    print("PASS preserved structural proof, mixed precedence and corrupted realization rejected")


def inventory() -> list[dict[str, str]]:
    require(sha(TABLE) == SURVEY, "changed frozen survey")
    with TABLE.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def run(baseline: Path, out: Path) -> None:
    tools = decode((out / "tools.json").read_bytes())
    driver = out / "production"
    for item in inventory():
        key = item["probe"]
        work = out / key
        folder = work / "source"
        folder.mkdir(parents=True)
        path = folder / (key + ".spock")
        data = (baseline / key / "source" / path.name).read_bytes()
        require(save(path, data) == item["source_sha256"], f"{key}: changed source")
        row = capture(driver, path, work)
        if row["exit"] == 0:
            case = dict(entry=path.name, model="sample", carrier="Actor", files={path.name: digest(data)})
            snapshot = Snapshot(decode((work / "record.json").read_bytes()), {path.name: data},
                                (work / "stdout").read_bytes())
            _, packet = observe(driver, tools["production"], case, snapshot)
            require(packet is not None, f"{key}: missing certificate packet")
            save(work / "packet.json", packet)
    differences = compare(baseline, out, tools["production"], out / "comparison.tsv")
    require(not differences, f"unexpected outcomes {differences}")
    controls(out, tools)
    require(installations(out, original=True) == decode((out / "installations.json").read_bytes()),
            "installation drift")


def compare(baseline: Path, out: Path, tools: dict, destination: Path) -> set[str]:
    """Return all deviations from the expected nine changes and retain every row."""
    counts = Counter()
    changed, additional, unexpected = [], [], []
    total_before = total_after = gap_before = gap_after = post_proposal_ms = 0
    with destination.open("x", newline="") as stream:
        table = csv.writer(stream, delimiter="\t", lineterminator="\n")
        table.writerow(["probe", "before", "after", "old_exit", "new_exit", "old_seconds",
                        "new_seconds", "saved_seconds", "old_detail", "new_detail"])
        for item in inventory():
            key = item["probe"]
            before = item["validated"]
            status, detail, code = reading(out, key, {"sha256": item["source_sha256"]}, tools)
            work = out / key
            path = work / "source" / (key + ".spock")
            new = row_at(work, path)
            old = row_at(baseline / key, baseline / key / "source" / path.name)
            if code != 150:
                pins = tools if new["attempts"] else dict(spock="not_run", exporter="not_run", checker=None)
                require(new["evidence"]["identity"]["tools"] == pins, f"{key}: wrong tools")
            if code == 0 and old["exit"] == 0:
                require(new["artifact"] == old["artifact"]
                        and new["evidence"]["conclusion"] == old["evidence"]["conclusion"],
                        f"{key}: changed claim, endpoint or requests")
            if code == 0 and old["exit"] != 0:
                additional.append(key)
            a = decode((baseline / key / "record.json").read_bytes())["wall_ns"]
            b = decode((work / "record.json").read_bytes())["wall_ns"]
            total_before += a
            total_after += b
            table.writerow([key, before, status, old["exit"], code, a / 1e9, b / 1e9, (a-b) / 1e9,
                            item["detail"], detail])
            counts[status] += 1
            if status != before:
                changed.append(key)
            if key in GAPS:
                attempt, = old["attempts"]
                require(old["exit"] == 150 and "}: verify:" in old["error"], "wrong baseline failure")
                post_proposal_ms += attempt["wall_ms"] - attempt["proposal_ms"]
                gap_before += a
                gap_after += b
                expected = ("unsupported", "production proof capability: " + GAPS[key], 15)
                if len(new["attempts"]) != 1 or new["strategy"] != "parametric":
                    unexpected.append(key)
            else:
                expected = (before, item["detail"], int(item["exit"]))
            if (status, detail, code) != expected:
                unexpected.append(key)
            if key in DEFECTS:
                print(key, code, detail)
    print(counts, "changed", changed, "additional certificates", additional)
    print("CLI seconds before / after / saved", total_before/1e9, total_after/1e9,
          (total_before-total_after)/1e9)
    print("Nine gaps before / after / saved", gap_before/1e9, gap_after/1e9,
          (gap_before-gap_after)/1e9, "baseline post-proposal seconds", post_proposal_ms/1000)
    return set(unexpected) | (set(changed) ^ GAPS.keys())


def baseline_check(baseline: Path) -> None:
    """The unmodified original captures must fail exactly the nine new expectations."""
    pins = decode((baseline / "tools.json").read_bytes())["production"]["tools"]
    with TemporaryDirectory(dir="/private/tmp") as folder:
        differences = compare(baseline, baseline, pins, Path(folder) / "old.tsv")
    require(differences == GAPS.keys(), f"unexpected baseline deviations {differences}")
    print("PASS baseline misses all nine production refusals")


if __name__ == "__main__":
    action = {"prepare": prepare, "run": run, "baseline": baseline_check}[sys.argv[1]]
    action(*(Path(arg).resolve(strict=True) for arg in sys.argv[2:]))
