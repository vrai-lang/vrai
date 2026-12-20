"""Public development gate. The original #576 trial is closed."""

from pathlib import Path
import sys

from blind import check_installation, installation_lock
from challenge.development import run
from challenge.trial import same_requests
from cohort_sources import git
from driver import decode, digest, encode, require


FIXTURE = Path(__file__).resolve().parents[1] / "fixtures" / "barrier"
MODEL = "example"
CARRIER = "Peer"


def check_pair(subject: dict, artifact: dict) -> None:
    """Check the expected requests and diagnosis before exact kernel replay."""
    expected = dict(entry="safe.spock", selection=MODEL, carrier=CARRIER, stem="n", anchor=2,
                    deadlock=True, generated=0, assumptions=[], inductive=[],
                    invariants=[["State", "property"], ["State", "strengthening"]])
    require(encode(subject) == encode(expected), "wrong barrier family or requests")
    require(artifact["selection"] == MODEL and artifact["surface"]["entry"] == "mutant.spock",
            "wrong mutant subject")
    same_requests(subject, MODEL, artifact["surface"])
    evidence = artifact["evidence"]
    require(set(evidence) == {"failure"}, "expected a mutant violation")
    failure = evidence["failure"]
    reason = dict(invariant=dict(owner="State", member="property", occurrence=0, slot=0))
    require(encode(failure["reason"]) == encode(reason), "wrong barrier failure")
    require(isinstance(failure["trace"], list) and len(failure["trace"]) == 6,
            "expected a six-state barrier trace")


def stage(work: Path, row: dict) -> None:
    """Replay the actual CLI artifact against the independently exported graph."""
    body = (work / "packet.json").read_bytes()
    require(digest(body) == row["evidence"]["receipt"], "changed receipt packet")
    packet = decode(body)
    require(encode(packet["artifact"]) == encode(row["artifact"]), "changed artifact")
    directory = work / "check"
    directory.mkdir(mode=0o700)
    request = packet["request"]
    (directory / "selection").write_text(request["identity"]["model"]["binding"]["model"])
    (directory / "surface.json").write_bytes(encode(request["surface"]))
    if row["strategy"] == "parametric":
        (directory / "family").write_text(request["domain"]["positive_atoms"]["carrier"])
    else:
        (directory / "candidate.json").write_bytes(encode(packet["artifact"]))


def installed(installation: Path, out: Path) -> None:
    out.mkdir(mode=0o700)
    revision = git("rev-parse", "HEAD").decode().strip()
    lock = installation_lock(installation, revision, revision)
    (out / "installation.json").write_bytes(encode(lock))
    family = run(installation, lock["tools"], out / "safe", FIXTURE / "safe.spock",
                 MODEL, CARRIER, None)
    mutant = run(installation, lock["tools"], out / "mutant", FIXTURE / "mutant.spock",
                 MODEL, None, None)
    require(family["exit"] == 0 and mutant["exit"] == 1
            and mutant["evidence"]["conclusion"]["status"] == "violation",
            "expected a certified family and a reached invariant violation")
    check_pair(family["artifact"]["subject"], mutant["artifact"])
    check_installation(installation, lock)
    stage(out / "safe", family)
    stage(out / "mutant", mutant)


if __name__ == "__main__":
    installed(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]))
