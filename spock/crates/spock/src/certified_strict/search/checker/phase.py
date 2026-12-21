"""Embedded private checker. One guarded phase, one exact workspace inventory."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


def inventory() -> dict[str, str]:
    hashes = {}
    for path in Path.cwd().iterdir():
        if path.is_symlink() or not path.is_file():
            sys.exit("indirect checker member")
        hashes[path.name] = sha256(path.read_bytes()).hexdigest()
    return hashes


def main() -> None:
    bootstrap, lane, lane_pin, guard_pin, lean, library, phase, expected = sys.argv[1:]
    outputs = {
        "B1Select": {"proposal.json"},
        "B1Provider": {"B1Provider.olean"},
        "B1Emit": {"proposal.json", "checked.packet"},
    }[phase]
    before = inventory()
    if before != json.loads(expected) or outputs.intersection(before):
        sys.exit("unexpected checker inputs")
    if phase == "B1Emit":
        library += ":" + str(Path.cwd())
    # -B alone still permits cached imports. Execute the embedded loader,
    # which checks both source buffers before the lane can request a slot.
    cmd = [sys.executable, "-IBS", "-c", bootstrap, lane, lane_pin, guard_pin,
           "--lean-path", library, lean,
           "-j1", "-M16384", "-s65536", "-DwarningAsError=true"]
    if phase == "B1Provider":
        cmd.extend(["-o", "B1Provider.olean"])
    run = subprocess.run([*cmd, phase + ".lean"], capture_output=True)
    if run.returncode:
        sys.exit(run.returncode if run.returncode > 0 else 128 - run.returncode)
    guard = json.loads(run.stderr)
    if guard["exit"] != 0 or guard["mode"] != "direct" or guard["stop_reason"] is not None:
        sys.exit("guard rejected phase")
    after = inventory()
    if after.keys() != before.keys() | outputs or not before.items() <= after.items():
        sys.exit("checker workspace changed")
    audit = None
    if phase == "B1Emit":
        audits = re.findall(rb"provider checked [0-9]+ constants and [0-9]+ imports", run.stdout)
        if len(audits) != 1 or Path("checked.packet").read_bytes() != Path("packet.json").read_bytes():
            sys.exit("missing audit or wrong proof input")
        audit = audits[0].decode("ascii")
    print(json.dumps(dict(phase=phase, files=after, audit=audit, wall=guard["wall"],
                          peak_bytes=guard["peak_bytes"])), file=sys.stderr)
    if phase == "B1Emit":
        print("certified")


if __name__ == "__main__":
    main()
