"""Sealed handshake provider. Invoked by the strict parent with its digest and identity."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SIGNED = "2f5d75c14e31ea2000416b03db0ea16d04d2193f"
CONTRACT = "vrai.handshake-source/1"
# Rust's executed IR digest includes both terminal calls and their receiver sites.
IR = "d3e00833dc43c689036d0ec0b96984a438018b06babd581a1c005af89898391d"


def select(packet: bytes, expected: bytes, digest: str, contract: str) -> str:
    if contract != CONTRACT:
        raise ValueError("no fallback provider")
    if sha256(packet).hexdigest() != digest:
        raise ValueError("parent packet mismatch")
    data = json.loads(packet)
    if data["schema"] != "vrai.rust-search/1" or "contract" in data:
        raise ValueError("expected checker-free packet")
    parent = json.loads(expected)
    if data["requested"] != parent or data["observed"] != parent:
        raise ValueError("crossed invocation")
    if (parent["entry"], parent["model"]) != ("two_phase_handshake.spock", "mc"):
        raise ValueError("outside handshake scope")
    encoded = json.dumps(data["program"], sort_keys=True, separators=(",", ":")).encode()
    if sha256(encoded).hexdigest() != IR:
        raise ValueError("terminal program mismatch")
    return parent["run"]


def verify(work: Path, data: bytes, expected: bytes, digest: str) -> dict:
    run = select(data, expected, digest, CONTRACT)
    policy = (HERE / "issuer-policy.json").read_bytes()
    if json.loads(policy) != dict(contract=CONTRACT, pending=[], signedAt=SIGNED,
                                  active=["F0029.RustSearch.Run.verified"]):
        raise ValueError("unsigned installed policy")
    (work / "issuer-policy.json").write_bytes(policy)
    (work / "rust-run.json").write_bytes(data)
    (work / "expected.json").write_bytes(expected)
    shutil.copyfile(HERE / "original.json", work / "original.json")
    lean, = (HERE.parent / "tools").read_text().splitlines()
    for module in ("Crossing", "IssuerData", "IssuerKernel", "RustSearchVerify", "IssuerAudit"):
        filename = module + ".lean"
        shutil.copyfile(HERE / filename, work / filename)
        subprocess.run([lean, "-j1", "-M16384", "-s65536", "-DwarningAsError=true",
                        "-o", module + ".olean", filename], cwd=work, check=True,
                       env={"LEAN_PATH": f"{work}:{HERE / 'lib'}"}, stdout=sys.stderr)
    if (work / "rust-run.json").read_bytes() != data or (work / "expected.json").read_bytes() != expected:
        raise ValueError("changed proof input")
    answer = json.loads((work / "verified.json").read_bytes())
    if answer != dict(contract=CONTRACT, model="mc", run=run,
                      result=dict(kind="closure", entries=4)):
        raise ValueError("wrong issuing response")
    return answer


def main() -> None:
    digest, identity = sys.argv[1:]
    packet = Path("rust-run.json")
    if packet.is_symlink() or not packet.is_file() or Path("claim.json").exists():
        raise ValueError("invalid handshake stage")
    data = packet.read_bytes()
    with TemporaryDirectory(dir=Path.cwd()) as folder:
        result = verify(Path(folder), data, identity.encode(), digest)
    if packet.read_bytes() != data:
        raise ValueError("parent input changed")
    claim = dict(schema="vrai.rust-search-claim/3", input=digest, **result)
    encoded = json.dumps(claim, separators=(",", ":")).encode()
    with Path("claim.json").open("xb") as target:
        target.write(encoded)
    print("contract", result["contract"], file=sys.stderr)
    print("claim-sha256", sha256(encoded).hexdigest(), file=sys.stderr)
    print("certified")


if __name__ == "__main__":
    main()
