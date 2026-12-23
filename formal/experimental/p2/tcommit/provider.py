"""One structural tcommit attempt. The caller owns the complete wire and digest."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HOME = Path(__file__).resolve().parent
SIGNED = "e890ad778f0d0f4913107b77cbffb322f897fe8d"
TAG = "vrai.tcommit-source/1"
ROOT = "F0029.RustSearch.Run.verified"
POLICY = dict(contract=TAG, pending=[], active=[ROOT], signedAt=SIGNED)
MODULES = ("Quantified", "QuantifiedRows", "MapRows", "StructuralRecursion",
           "TCommitStatement", "TCommitData", "MapInput", "MapPlain", "MapCorrespondence",
           "MapClosure", "MapEstablished", "TCommitKernel", "RustSearchVerify",
           "MapControls", "TCommitAudit")
PINS = {
    "statement.json": "fd1a9b8d940d541115f8781f1fdc8ffb4784be1e057070df00e05bce4e1fe353",
    "issuance-constants.json": "5fc582e5d203ee04531ba4b83d89897775e8c009108a28026687d42a0b0e71cc",
    "issuance-imports.json": "654dd9c7f629f001dd0453456a15c47b0eb2975b0805917b620f2f2e2865b5ce",
}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def verify(work: Path, data: bytes, expected: bytes, digest: str) -> dict:
    require(sha256(data).hexdigest() == digest, "parent digest mismatch")
    wire, identity = json.loads(data), json.loads(expected)
    require(set(wire) == {"packet", "contract", "emissions"} and wire["contract"] == TAG,
            "wrong tcommit contract")
    packet = wire["packet"]
    require(packet["schema"] == "vrai.rust-search/1" and "contract" not in packet
            and packet["requested"] == packet["observed"] == identity, "crossed tcommit input")
    _, expanded, rows = json.loads((HOME / "quantified/rows.json").read_bytes())
    require(wire["emissions"] == rows and packet["cover"] == [s for s, _ in rows]
            and packet["program"] == expanded, "wrong ordered tcommit replay")
    policy = (HOME / "active.json").read_bytes()
    require(json.loads(policy) == POLICY, "unsigned tcommit policy")
    (work / "policy.json").write_bytes(policy)
    (work / "rust-run.json").write_bytes(data)
    parent = json.dumps(dict(identity=identity)).encode()
    (work / "parent.json").write_bytes(parent)
    shutil.copyfile(HOME / "graph.json", work / "graph.json")
    lean, = (HOME.parent / "tools").read_text().splitlines()
    for name in MODULES:
        file = name + ".lean"
        shutil.copyfile(HOME / file, work / file)
        subprocess.run([lean, "-j1", "-s65536", "-M12000", "-DwarningAsError=true",
                        "-o", name + ".olean", file], cwd=work, check=True, stdout=sys.stderr,
                       env=dict(LEAN_PATH=f"{work}:{HOME / 'modules'}",
                                VRAI_QUANTIFIED_ROWS=str(HOME / "quantified"),
                                VRAI_TCOMMIT_INSTALLED="1"))
    require((work / "rust-run.json").read_bytes() == data and
            (work / "parent.json").read_bytes() == parent and
            (work / "policy.json").read_bytes() == policy, "changed tcommit inputs")
    for file, pin in PINS.items():
        require(sha256((work / file).read_bytes()).hexdigest() == pin, f"issuer drift in {file}")
    result = json.loads((work / "proposal.json").read_bytes())
    require(result == dict(contract=TAG, model="three_rms", run=identity["run"],
                           result=dict(kind="closure", entries=34)), "wrong tcommit proposal")
    return dict(schema="vrai.rust-search-claim/3", input=digest, **result)


if __name__ == "__main__":
    digest, parent = sys.argv[1:]
    path = Path("rust-run.json")
    data = path.read_bytes()
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        claim = verify(Path(tmp), data, parent.encode(), digest)
    require(path.read_bytes() == data, "changed parent wire")
    encoded = json.dumps(claim, separators=(",", ":")).encode()
    with Path("claim.json").open("xb") as dest:
        dest.write(encoded)
    print("contract", TAG, file=sys.stderr)
    print("claim-sha256", sha256(encoded).hexdigest(), file=sys.stderr)
    print("certified")
