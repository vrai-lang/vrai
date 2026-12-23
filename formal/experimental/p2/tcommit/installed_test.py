"""Recheck both installed wires, then challenge the actual compiled gate."""
import json
from pathlib import Path
import runpy
import sys

from capture import MODEL, SOURCE, digest, encode, require
from issuer import controls
from provider import TAG

ORDER = runpy.run_path(str(Path(__file__).resolve().parents[2] / "f0029/rust_search_order.py"))


def audit(out: Path) -> None:
    install = out / "install"
    home = install / "checker/tcommit"
    lean = Path((home.parent / "tools").read_text().strip())
    verify = runpy.run_path(str(home / "provider.py"))["verify"]
    normal, original = ORDER["execute"](install / "spock", SOURCE, MODEL, 0)
    src, expanded, rows = json.loads((out / "quantified/rows.json").read_bytes())
    require(original == src and len(rows) == 34 and sum(len(es) for _, es in rows) == 93,
            "changed quantified replay")
    runs, inputs = set(), set()
    for label in ("a", "b"):
        base = out / "tcommit" / label
        result = json.loads((base / "report.json").read_bytes())
        raw, = [line.removeprefix(b"p2-packet ") for line in (base / "stderr.log").read_bytes().splitlines()
                if line.startswith(b"p2-packet ")]
        wire = json.loads(raw)
        packet, claim = wire["packet"], result["claim"]
        evidence = result["evidence"]
        cert = evidence["certification"]
        require(result["verdict"] == "certified" and result["exit"] == result["engine"]["exit"] == 0
                and ORDER["stable"](result["engine"]["report"]) == normal and normal["generated"] == 94
                and packet["program"] == expanded and packet["cover"] == [s for s, _ in rows]
                and wire["emissions"] == rows and wire["contract"] == claim["contract"] == TAG
                and result["order"] == dict(status="eligible", ir_sha256=digest(encode(expanded)),
                                            packet_sha256=digest(raw))
                and claim["input"] == cert["receipt"] == digest(raw)
                and claim["run"] == packet["requested"]["run"] == result["invocation"]
                and cert["status"] == "safe" and cert["scope"] == "source_model" and cert["obligations"] == 34
                and [c["key"]["name"] for c in evidence["claims"]] == ["State::consistent"]
                and [m["obligation"] for m in evidence["mandatory"]] == ["initialization", "type_checks"]
                and all(m["certified"]["status"] == "established" for m in evidence["mandatory"]),
                "installed receipt or execution mismatch")
        proof = base / "proof"
        proof.mkdir(mode=0o700)
        require(verify(proof, raw, encode(packet["requested"]), claim["input"]) == claim,
                "independent proof mismatch")
        runs.add(claim["run"])
        inputs.add(claim["input"])
        print(label, claim, flush=True)
    require(len(runs) == len(inputs) == 2, "duplicate capture")
    a = out / "tcommit/a/proof"
    (a / "modules").symlink_to(home / "modules", target_is_directory=True)
    controls(lean, a, out / "tcommit/b/proof", installed=True)


if __name__ == "__main__":
    audit(Path(sys.argv[1]).resolve())
