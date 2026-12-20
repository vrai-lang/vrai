"""Test the private F0029 wire schema on genuine captures and malformed variants."""
from __future__ import annotations

import json
from pathlib import Path
import sys

from jsonschema import Draft202012Validator


SCHEMA = Path(__file__).resolve().parents[3] / "docs/research/f0029-rust-evidence.schema.json"
BASE = ["initialization", "type_checks"]
ENABLED = [*BASE, "deadlock"]


def check(captures: Path) -> None:
    schema = json.loads(SCHEMA.read_bytes())
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    for model in ("mc", "one_proc", "three_rms", "two_procs"):
        packet = json.loads((captures / model / "rust-run.json").read_bytes())
        ir = packet["program"]["model"]
        enabled = model == "mc"
        if (ir["name"] != model or ir["deadlock"] is not enabled
                or packet["mandatory"] != (ENABLED if enabled else BASE)
                or packet["kind"] != ("invariant" if model == "two_procs" else "ok")):
            raise ValueError(f"{model}: unexpected input capture")
        for error in validator.iter_errors(packet):
            raise ValueError(f"{model}: genuine packet rejected at {error.json_path}: {error.message}")
        print(f"{model}: accepted {packet['kind']} with {packet['mandatory']}")

        def reject(label: str, variant: dict) -> None:
            if validator.is_valid(variant):
                raise ValueError(f"{model}: accepted {label}")
            print(f"{model}: rejected {label}")

        reject("missing mandatory", {k: v for k, v in packet.items() if k != "mandatory"})
        reject("missing type check", dict(packet, mandatory=["initialization", "deadlock"]
                                          if enabled else ["initialization"]))
        reject("omitted deadlock" if enabled else "spurious deadlock",
               dict(packet, mandatory=BASE if enabled else ENABLED))
        if enabled:
            reject("substituted deadlock", dict(packet, mandatory=[*BASE, "type_checks"]))
            reject("reordered checks", dict(packet, mandatory=["initialization", "deadlock", "type_checks"]))
        for label, changed in (
            ("missing policy", {k: v for k, v in ir.items() if k != "deadlock"}),
            ("numeric policy", dict(ir, deadlock=int(enabled))),
            ("substituted policy", dict(ir, deadlock=not enabled)),
        ):
            reject(label, dict(packet, program=dict(packet["program"], model=changed)))
        if packet["kind"] == "invariant":
            program = dict(packet["program"], model=dict(ir, deadlock=True))
            reject("enabled replay with matching inventory", dict(packet, program=program, mandatory=ENABLED))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
