"""Installed automatic selection on public development inputs only (#576)."""

from pathlib import Path
import sys

from blind import check_installation, command, installation_lock, invoke
from blind_evidence import Snapshot, materialize, observe
from cohort_sources import git
from driver import decode, digest, encode, require
from driver_report import report_for
from record_family_cases import GOALS, MODEL, PUBLISH, SPECS, fixtures


def run(installation: Path, tools: dict, out: Path, path: Path, model: str,
        carrier: str | None, retained: Path | None) -> dict:
    files = {path.name: path.read_bytes()}
    case = dict(entry=path.name, model=model, files={path.name: digest(files[path.name])})
    if carrier:
        case["carrier"] = carrier
    # A host interruption may leave completed development cases. Validate
    # the originals read-only and stage new observations separately.
    previous = retained / out.name if retained else None
    work = previous if previous and previous.exists() else out
    out.mkdir(mode=0o700)
    source = work / "source"
    args = command(installation, source, case)
    if work == out:
        source.mkdir(mode=0o700)
        materialize(source, case, files)
        record = invoke(args, source, work)
        (out / "record.json").write_bytes(encode(record))
    else:
        record = decode((work / "record.json").read_bytes())
        require(record["command"] == args, "retained command mismatch")
        (out / "retained.json").write_bytes(encode(record))
    print(path.name, record["exit"], record["wall_ns"] / 1e9, record["peak_bytes"], flush=True)
    require((source / path.name).read_bytes() == files[path.name], "changed source")
    stdout = (work / "stdout").read_bytes()
    require(record["stdout"] == digest(stdout) and record["stderr"] == digest((work / "stderr").read_bytes()),
            "changed host output")
    result, packet = observe(installation, tools, case, Snapshot(record, files, stdout))
    (out / "observed.json").write_bytes(encode(result))
    require(packet is not None, f"{path.name}: {result}")
    (out / "packet.json").write_bytes(packet)
    # CLI timings include fractional seconds. Only proof packets are integer-only.
    row = report_for(stdout, record["exit"], path.name, model, "auto")
    expected = ("parametric", "positive atom family") if carrier else ("finite", "fixed instance")
    require((row["strategy"], row["selection_reason"]) == expected and len(row["attempts"]) == 1,
            "unexpected selection or retry")
    print(result["strategy"], result["status"], result["receipt"], flush=True)
    return row


def development(installation: Path, root: Path, retained: Path | None = None) -> None:
    root.mkdir(mode=0o700)
    revision = git("rev-parse", "HEAD").decode().strip()
    lock = installation_lock(installation, revision, revision)
    if retained:
        check_installation(installation, decode((retained / "installation.json").read_bytes()))
    (root / "installation.json").write_bytes(encode(lock))
    prepared, premature = fixtures(root)
    for path, model, carrier, anchor, bound, deadlock, names in [
        (PUBLISH, "workers", "Worker", 2, 0, True, ["recorded"]),
        (PUBLISH.with_name("bounded_publish.spock"), "workers", "Worker", 2, 1, True, ["recorded"]),
        (SPECS / "tcommit.spock", MODEL, "RM", 3, 0, False, ["consistent"]),
        (prepared, MODEL, "RM", 3, 0, True, GOALS),
    ]:
        row = run(installation, lock["tools"], root / path.stem, path, model, carrier, retained)
        scope = row["artifact"]["subject"]
        require(row["exit"] == 0 and scope["anchor"] == anchor and scope["generated"] == bound
                and scope["deadlock"] is deadlock and scope["invariants"] == [["State", n] for n in names]
                and scope["inductive"] == [] and scope["assumptions"] == [],
                f"wrong certified subject for {path.name}")
    row = run(installation, lock["tools"], root / premature.stem, premature, MODEL, None, retained)
    failure = row["artifact"]["evidence"]["failure"]
    require(row["exit"] == 1 and len(failure["trace"]) == 2 and failure["reason"] == dict(
        invariant=dict(owner="State", member="all_prepared", occurrence=1, slot=1)),
        "expected a one-step violation of the second request")
    check_installation(installation, lock)
    print("PASS four structural families and one reachable invariant violation", flush=True)


if __name__ == "__main__":
    development(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]),
                Path(sys.argv[3]).resolve(strict=True) if len(sys.argv) == 4 else None)
