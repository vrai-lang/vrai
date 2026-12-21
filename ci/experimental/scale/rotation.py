"""Source-profile preflight on the exact B0 installation. No claim writer."""
import json
import os
import re
import runpy
import sys
import time
from hashlib import sha256
from pathlib import Path

import chunks
from process_budget import Budget, monitor


def wire(front: Path) -> str:
    # Keep B0's quotation and ordinary checker proof. Only row validation
    # and the final assembly are split out for the scale experiment.
    raw = (front / "B0V1Kernel.lean").read_bytes()
    if sha256(raw).hexdigest() != "4ef24534d09e7705d4d9a91176b06bec7224d1830e84a472095a8b6558fdc5f5":
        raise ValueError("unexpected B0 kernel source")
    pre, _ = raw.decode().split("\ntheorem established : CheckedPacket contract")
    return pre + """
def capture := proposedPacket
#print axioms checked
end Kernel
end F0029.RustSearch
"""


def preflight(out: Path) -> None:
    checker = out / "install/checker"
    front = checker / "front/source"
    driver = runpy.run_path(str(checker / "rust_search_check.py"))
    plan = json.loads((front / "plan.json").read_bytes())
    start = time.monotonic()
    data = (out / "rust-run.json").read_bytes()
    digest = sha256(data).hexdigest()
    if re.findall(r"ROTATION 625 \d+ (\w+) ", (out / "capture.log").read_text()) != [digest]:
        raise ValueError("unexpected rotation input")
    wd = out / "probe"
    wd.mkdir(mode=0o700)
    os.chdir(wd)
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    budget = Budget(start, (checker / "tools").read_text().strip(), f"{wd}:{checker / 'modules'}")
    Path("B0V1Select.lean").write_bytes((front / "B0V1Select.lean").read_bytes())
    budget.phase("selection", ["B0V1Select"], emit=False)
    driver["compiled_imports"](wd / "selection-imports.json", plan["selection"])
    if Path("route").read_text() != "vrai.b0-source/1":
        raise ValueError("the rotation was excluded from B0")
    proposed = json.loads(Path("proposal.json").read_bytes())
    if proposed["result"] != {"kind": "closure", "entries": 625}:
        raise ValueError("unexpected B0 proposal")
    print("B0_PROPOSAL", proposed, digest)
    Path("Wire.lean").write_text(wire(front))
    budget.phase("plain", ["Wire"])
    log = Path("Wire.log").read_text()
    chunks.audit(log.replace("F0029.RustSearch.Kernel.", "F0029.Indexed.Sample."), ["checked"])
    print(log.strip())
    if packet.read_bytes() != data or (out / "rust-run.json").read_bytes() != data:
        raise ValueError("changed packet")
    budget.check()
    print("B0_PLAIN", digest, budget.elapsed(), budget.peak + monitor())


if __name__ == "__main__":
    preflight(Path(sys.argv[1]).resolve())
