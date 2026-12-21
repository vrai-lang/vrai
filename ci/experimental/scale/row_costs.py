"""Diagnostic kernels over the same fresh packet. No join, receipt or shared outputs."""
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
import time

from chunk_plan import audit, fingerprint, intact
from process_budget import Budget, monitor
import rotation

# Early and late full slices of the 625-state packet, in each table's own order.
OFFSETS = (32, 544)
WIDTH = 16


def samples(file: Path, expected: list[str]) -> list[tuple[str, int]]:
    points = [line.split() for line in file.read_text().splitlines()]
    if [key for key, _ in points] != [*expected, "end"]:
        raise ValueError("missing, repeated or misordered samples")
    intervals = [(key, int(b) - int(a)) for (key, a), (_, b) in zip(points, points[1:])]
    if any(ns <= 0 for _, ns in intervals):
        raise ValueError("non-increasing sample clock")
    return intervals


def probe(family: str) -> tuple[str, list[str]]:
    base = Path(__file__).resolve().with_name(family + ".lean").read_text()
    tests = re.findall(r"^noncomputable def (cost\w+) ", base, re.M)
    lines = [base, 'set_option Elab.async false']
    keys = []
    for offset in OFFSETS:
        for name in tests:
            key = f"{name}_{offset}"
            keys.append(key)
            lines.extend([f'run_cmd do tick "{family}" "{key}"',
                          f'theorem {key} : {name} {offset} = true := by decide +kernel'])
    lines.append(f'run_cmd do tick "{family}" "end"')
    lines.extend(f"#print axioms {k}" for k in keys)
    lines.append("end F0029.Indexed.Sample")
    return "\n".join(lines) + "\n", keys


def run(out: Path) -> None:
    rotation.build(out)
    checker = out / "install/checker"
    work = out / "row-costs"
    work.mkdir(mode=0o700)
    os.chdir(work)
    budget = Budget(time.monotonic(), (checker / "tools").read_text().strip(),
                    f"{work}:{out / 'imports'}:{checker / 'modules'}")
    data = (out / "rust-run.json").read_bytes()
    digest = sha256(data).hexdigest()
    if re.findall(r"ROTATION 625 \d+ (\w+) ", (out / "capture.log").read_text()) != [digest]:
        raise ValueError("unexpected capture")
    packet = Path("rust-run.json")
    packet.write_bytes(data)
    pins = {packet: digest}
    inputs = rotation.additions(625, checker / "front/source")
    # CorePlan uses only the packet and decoded rows. Avoid evaluating
    # the entire IR cover before measuring individual IR slices.
    inputs["CorePlan"] = inputs["CorePlan"].replace("import Attach\n", "import PacketInput\n")
    stages = [["Seed", "Wire"], ["PacketInput"], ["Mapping", "CorePlan"], ["SourceSeed"]]
    families = ["SourceCosts", "IRCosts", "CoreCosts"]
    keys = {}
    for name in families:
        inputs[name], keys[name] = probe(name)
    for name in [x for group in stages for x in group] + families:
        file = Path(name + ".lean")
        file.write_text(inputs[name])
        pins[file] = fingerprint(file)
    print("PROFILE_PACKET", digest)
    for group in stages:
        intact(pins)
        budget.phase(group[0], group)
        for name in group:
            audit(Path(name + ".log").read_text(),
                  re.findall(r"^#print axioms (\w+)$", inputs[name], re.M))
            obj = Path(name + ".olean")
            pins[obj] = fingerprint(obj)
    intact(pins)
    budget.phase("probes", families, emit=False)
    for name in families:
        audit(Path(name + ".log").read_text(), keys[name])
        for key, ns in samples(Path(name), keys[name]):
            print("ROW_COST", name, key, ns, f"{ns / WIDTH / 1e6:.4f}", "ms/row")
    intact(pins)
    if (out / packet).read_bytes() != data or Path("claim.json").exists():
        raise ValueError("changed packet or unexpected claim")
    budget.check()
    print("PROFILE_END", digest, budget.elapsed(), budget.peak + monitor())


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
