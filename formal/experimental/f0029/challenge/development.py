"""Installed automatic selection on public development inputs only (#576)."""

from pathlib import Path
import sys

from blind import check_installation, command, installation_lock, invoke
from blind_evidence import Snapshot, materialize, observe
from cohort_sources import git
from driver import decode, digest, encode, require
from record_family_cases import GOALS, MODEL, PUBLISH, SPECS, fixtures


def run(installation: Path, tools: dict, out: Path, path: Path, model: str,
        carrier: str | None) -> dict:
    files = {path.name: path.read_bytes()}
    case = dict(entry=path.name, model=model, files={path.name: digest(files[path.name])})
    if carrier:
        case["carrier"] = carrier
    source = out / "source"
    source.mkdir(parents=True, mode=0o700)
    materialize(source, case, files)
    record = invoke(command(installation, source, case), source, out)
    (out / "record.json").write_bytes(encode(record))
    print(path.name, record["exit"], record["wall_ns"] / 1e9, record["peak_bytes"], flush=True)
    require((source / path.name).read_bytes() == files[path.name], "changed source")
    stdout = (out / "stdout").read_bytes()
    result, packet = observe(installation, tools, case, Snapshot(record, files, stdout))
    (out / "observed.json").write_bytes(encode(result))
    require(packet is not None, f"{path.name}: {result}")
    (out / "packet.json").write_bytes(packet)
    row = decode(stdout)
    expected = ("parametric", "positive atom family") if carrier else ("finite", "fixed instance")
    require((row["strategy"], row["selection_reason"]) == expected and len(row["attempts"]) == 1,
            "unexpected selection or retry")
    print(result["strategy"], result["status"], result["receipt"], flush=True)
    return row


def development(installation: Path, root: Path) -> None:
    root.mkdir(mode=0o700)
    revision = git("rev-parse", "HEAD").decode().strip()
    lock = installation_lock(installation, revision, revision)
    (root / "installation.json").write_bytes(encode(lock))
    prepared, premature = fixtures(root)
    for path, model, carrier, anchor, bound, deadlock, names in [
        (PUBLISH, "workers", "Worker", 2, 0, True, ["recorded"]),
        (PUBLISH.with_name("bounded_publish.spock"), "workers", "Worker", 2, 1, True, ["recorded"]),
        (SPECS / "tcommit.spock", MODEL, "RM", 3, 0, False, ["consistent"]),
        (prepared, MODEL, "RM", 3, 0, True, GOALS),
    ]:
        row = run(installation, lock["tools"], root / path.stem, path, model, carrier)
        scope = row["artifact"]["subject"]
        require(row["exit"] == 0 and scope["anchor"] == anchor and scope["generated"] == bound
                and scope["deadlock"] is deadlock and scope["invariants"] == [["State", n] for n in names]
                and scope["inductive"] == [] and scope["assumptions"] == [],
                f"wrong certified subject for {path.name}")
    row = run(installation, lock["tools"], root / premature.stem, premature, MODEL, None)
    failure = row["artifact"]["evidence"]["failure"]
    require(row["exit"] == 1 and len(failure["trace"]) == 2 and failure["reason"] == dict(
        invariant=dict(owner="State", member="all_prepared", occurrence=1, slot=1)),
        "expected a one-step violation of the second request")
    check_installation(installation, lock)
    print("PASS four structural families and one reachable invariant violation", flush=True)


if __name__ == "__main__":
    development(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]))
