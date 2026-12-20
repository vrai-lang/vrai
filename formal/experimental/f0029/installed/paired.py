"""Installed CP8 measurements, using ordinary sources and automatic selection."""
from pathlib import Path
import subprocess
import sys

from blind import check_installation, command, installation_lock, invoke
from blind_evidence import Snapshot, observe
from challenge.development import run
from challenge.trial import same_requests
from cohort_sources import git
from driver import (PRODUCTION_ENDPOINT, PRODUCTION_LEAVES, STRUCTURAL_ENDPOINT,
                    decode, digest, encode, require)
from driver_report import report_for
from generator.acceptance import CARRIER, FIXTURE, MODEL, check_pair, stage
from generator.deadlock import create
from installed.package import ROOT, source
from installed.reject import LOCKAGE, check_rejection


def preflight() -> None:
    subprocess.run(["just", "--justfile", str(ROOT / "challenge/justfile"), "preflight"], check=True)


def installations(drivers: Path, *, original: bool = False) -> dict[str, dict]:
    revision = git("rev-parse", "HEAD").decode().strip()
    # The historical admission comparison also predates the shared actor witness.
    driver_revision = "ff633e585551d44c7a63c89324dbe6c66077123c" if original else revision
    pins = decode((drivers / "tools.json").read_bytes())
    locks = {}
    for profile in ("structural", "production"):
        directory = drivers / profile
        templates = directory / "proof-only/production"
        require(templates.is_dir() == (profile == "production"), "wrong installed capability")
        if templates.is_dir():
            for leaf in PRODUCTION_LEAVES:
                require((templates / (leaf + ".lean")).read_bytes() == source(leaf, original=original),
                        f"changed production leaf {leaf}")
        lock = installation_lock(directory, driver_revision, revision)
        require(lock["tools"] == pins[profile], f"{profile} differs from CP4")
        locks[profile] = lock
    for name in ("spock", "exporter"):
        require(pins["structural"][name] == pins["production"][name], f"different {name}")
    return locks


def subject(row: dict, profile: str, model: str, carrier: str, surface: dict) -> bytes:
    """Everything that must stay equal across repetitions and installations."""
    evidence = row["evidence"]
    expected = {"production": PRODUCTION_ENDPOINT, "structural": STRUCTURAL_ENDPOINT}
    require(row["exit"] == 0 and row["verification"][-1]["backing"] == profile
            and row["artifact"]["required_endpoint"] == expected[profile], "wrong family backing")
    scope = row["artifact"]["subject"]
    require(scope["anchor"] == 2 and scope["carrier"] == carrier and scope["deadlock"] is True
            and scope["generated"] == 0 and scope["assumptions"] == [] and scope["inductive"] == []
            and scope["invariants"] == [["State", "property"], ["State", "strengthening"]],
            "wrong anchor, predicates or settings")
    same_requests(scope, model, surface)
    identity = evidence["identity"]
    return encode([scope, surface, identity["graph"], identity["settings"], identity["certification"],
                   identity["profile"], row["limits"], evidence["domain"], evidence["method"],
                   evidence["claims"], evidence["mandatory"], evidence["conclusion"]])


def cost(work: Path, row: dict) -> dict:
    record = decode((work / "record.json").read_bytes())
    require(all(type(n) is int and n > 0 for n in
                (record["wall_ns"], record["peak_bytes"], row["peak_bytes"])), "missing CLI metrics")
    return dict(invocation=row["invocation"], receipt=row["evidence"]["receipt"],
                wall_ns=record["wall_ns"], peak_bytes=max(record["peak_bytes"], row["peak_bytes"]),
                verify_ns=round(sum(p["wall"] for p in row["verification"]) * 1e9))


def timed(driver: Path, tools: dict, work: Path, path: Path, model: str, carrier: str) -> dict:
    """Keep Program.files fixed across runs. Only the output directory varies."""
    work.mkdir(mode=0o700)
    data = path.read_bytes()
    case = dict(entry=path.name, model=model, carrier=carrier, files={path.name: digest(data)})
    record = invoke(command(driver, path.parent, case), path.parent, work)
    (work / "record.json").write_bytes(encode(record))
    stdout = (work / "stdout").read_bytes()
    require(path.read_bytes() == data and record["stdout"] == digest(stdout)
            and record["stderr"] == digest((work / "stderr").read_bytes()), "changed capture")
    result, packet = observe(driver, tools, case, Snapshot(record, {path.name: data}, stdout))
    (work / "observed.json").write_bytes(encode(result))
    require(packet is not None, f"{path.name}: {result}")
    (work / "packet.json").write_bytes(packet)
    row = report_for(stdout, record["exit"], path.name, model, "auto")
    require(row["strategy"] == "parametric" and row["selection_reason"] == "positive atom family"
            and len(row["attempts"]) == 1, "unexpected selection or retry")
    print(path.name, record["exit"], record["wall_ns"] / 1e9, result["receipt"], flush=True)
    return row


def negative(driver: Path, tools: dict, out: Path, barrier: dict) -> None:
    preflight()
    mutant = run(driver, tools, out / "mutant", FIXTURE / "mutant.spock", MODEL, None, None)
    require(mutant["exit"] == 1 and mutant["evidence"]["conclusion"]["status"] == "violation",
            "missing invariant violation")
    check_pair(barrier, mutant["artifact"])
    stage(out / "mutant", mutant)

    blocked = out / "blocked"
    blocked.mkdir()
    path = create(blocked)
    case = dict(entry=path.name, model=MODEL, carrier=CARRIER, files={path.name: digest(path.read_bytes())})
    preflight()
    record = invoke(command(driver, blocked, case), blocked, blocked)
    (blocked / "record.json").write_bytes(encode(record))
    result, packet = observe(driver, tools, case,
                             Snapshot(record, {path.name: path.read_bytes()}, (blocked / "stdout").read_bytes()))
    require(record["exit"] == 15 and packet is None and result["strategy"] == "parametric"
            and result["status"] == "inconclusive" and "RecordStep" in result["reason"]
            and "case live" in result["reason"], "expected open family progress without a certificate")
    preflight()
    anchor = run(driver, tools, out / "deadlock", path, MODEL, None, None)
    failure = anchor["evidence"]["conclusion"]
    require(anchor["exit"] == 1 and failure["status"] == "required_violation"
            and failure["failure"] == "deadlock"
            and len(anchor["artifact"]["evidence"]["failure"]["trace"]) == 3,
            "expected a reached deadlock after both peers boot")
    stage(out / "deadlock", anchor)


def measure(drivers: Path, variation: Path, out: Path) -> None:
    require(digest(variation.read_bytes()) == LOCKAGE, "changed lockage source")
    check_rejection(drivers, variation)
    locks = installations(drivers)
    (out / "installations.json").write_bytes(encode(locks))
    costs = {}
    seen = set()
    receipts = set()
    barrier = None
    for family, path, model, carrier in [
        ("lockage", variation, "lockage", "Boat"),
        ("barrier", FIXTURE / "safe.spock", MODEL, CARRIER),
    ]:
        source = out / family / path.name
        source.parent.mkdir(mode=0o700)
        source.write_bytes(path.read_bytes())
        source.chmod(0o400)
        baseline = None
        for profile, lock in locks.items():
            for temperature in ("cold", "warm"):
                preflight()
                key = f"{family}-{profile}-{temperature}"
                print("Starting", key, flush=True)
                work = out / key
                require(source.read_bytes() == path.read_bytes(), "changed paired input")
                row = timed(drivers / profile, lock["tools"], work, source, model, carrier)
                surface = decode((work / "packet.json").read_bytes())["request"]["surface"]
                current = subject(row, profile, model, carrier, surface)
                if baseline is None:
                    baseline = current
                require(current == baseline, f"{key}: changed graph, settings or coverage")
                sample = cost(work, row)
                require(sample["invocation"] not in seen and sample["receipt"] not in receipts,
                        f"{key}: repeated invocation or receipt")
                seen.add(sample["invocation"])
                receipts.add(sample["receipt"])
                costs[key] = sample
                (work / "cost.json").write_bytes(encode(sample))
                if profile == "production" and temperature == "warm":
                    stage(work, row)
                    if family == "barrier":
                        barrier = row["artifact"]["subject"]
    (out / "costs.json").write_bytes(encode(costs))
    print("case total_s verify_s peak_MiB")
    for key, sample in costs.items():
        print(key, f"{sample['wall_ns']/1e9:.2f} {sample['verify_ns']/1e9:.2f} "
                   f"{sample['peak_bytes']/2**20:.1f}")
    print("pair added_s production_over_structural")
    for family in ("lockage", "barrier"):
        for temperature in ("cold", "warm"):
            base = costs[f"{family}-structural-{temperature}"]["wall_ns"]
            full = costs[f"{family}-production-{temperature}"]["wall_ns"]
            print(f"{family}-{temperature} {(full-base)/1e9:.2f} {full/base:.2f}", flush=True)

    require(barrier is not None, "missing production barrier")
    negative(drivers / "production", locks["production"]["tools"], out, barrier)
    for profile, lock in locks.items():
        check_installation(drivers / profile, lock)


if __name__ == "__main__":
    measure(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
