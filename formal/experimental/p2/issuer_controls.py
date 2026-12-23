"""Attack the isolated selector and independently replay the compiled gate on crossed inputs."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

from issuer import Compiler, CONTRACT, select


def reject(packet: bytes, parent: bytes, digest: str, reason: str, tag: str = CONTRACT) -> None:
    try:
        select(packet, parent, digest, tag)
    except ValueError as exc:
        if not str(exc).startswith(reason):
            raise
        print("selector refused", reason, flush=True)
        return
    raise AssertionError(f"selector accepted {reason}")


def replay(compiler: Compiler, baseline: Path, work: Path, packet: bytes, parent: bytes,
           error: str | None) -> None:
    work.mkdir(mode=0o700)
    for obj in baseline.glob("*.olean"):
        if obj.stem not in ("RustSearchVerify", "IssuerAudit"):
            shutil.copyfile(obj, work / obj.name)
    (work / "rust-run.json").write_bytes(packet)
    (work / "expected.json").write_bytes(parent)
    code = 0
    with (work / "gate.log").open("wb") as log:
        try:
            compiler.compile(work, "RustSearchVerify", log)
        except subprocess.CalledProcessError as exc:
            code = exc.returncode
    print(work.name, "gate exit", code, flush=True)
    if error is None:
        if code or not (work / "RustSearchVerify.olean").is_file():
            raise AssertionError("gate failed on unchanged capture")
    elif (code != 1 or error not in (work / "gate.log").read_text()
          or (work / "RustSearchVerify.olean").exists()):
        raise AssertionError(f"unexpected gate behavior for {work.name}")


def controls(compiler: Compiler, left: Path, right: Path, out: Path) -> None:
    out.mkdir(mode=0o700)
    raw, other = [(p / "rust-run.json").read_bytes() for p in (left, right)]
    parent, second = [(p / "expected.json").read_bytes() for p in (left, right)]
    pin = (left / "input").read_text()
    other_pin = (right / "input").read_text()
    if select(raw, parent, pin, CONTRACT) == select(other, second, other_pin, CONTRACT):
        raise ValueError("need two distinct invocations")
    reject(other, parent, pin, "parent packet")
    reject(other, parent, other_pin, "crossed invocation")
    reject(raw, parent, pin, "no fallback provider", "vrai.recording/1")
    replay(compiler, left, out / "original", raw, parent, None)
    replay(compiler, left, out / "crossed", other, second, "Type mismatch\n  Kernel.established")
    for case in ("site", "bind", "recording"):
        data = json.loads(raw)
        program = data["program"]
        if case == "site":
            program["terminal_calls"][0]["call"]["lo"] += 1
        elif case == "bind":
            original = json.loads((left / "original.json").read_bytes())["program"]
            idx = program["model"]["next"]
            program["actions"][idx]["body"] = original["actions"][idx]["body"]
        else:
            data.update(schema="vrai.rust-search/3", contract="vrai.recording/1")
        changed = json.dumps(data, separators=(",", ":")).encode()
        recording = case == "recording"
        reject(changed, parent, sha256(changed).hexdigest(),
               "expected checker-free packet" if recording else "terminal program")
        replay(compiler, left, out / case, changed, parent,
               "expected checker-free capture" if recording else "Type mismatch\n  Kernel.established")


if __name__ == "__main__":
    lib, lane, lean, a, b, work = (Path(arg).absolute() for arg in sys.argv[1:])
    controls(Compiler(lib, lane, lean), a, b, work)
