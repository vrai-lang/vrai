"""Check one installation across seven fresh runs and compare the signed proof inventories."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from installed import ORDER, READY, require
from tcommit.provider import PINS, TAG

# Exact compiled Run.verified inventories from the retained #605 and #621 packets.
B0 = ("9db694e39531d2d8d71e3e2a28a9d3bc17517f8b45229ad544c81870e8279e68",
      "5d8f4a4d95435cb6be0596ca59fed41b8974c447f0e25de074acaccbae0adabd")
HANDSHAKE = ("5a1c133793ae175aa07f9ff05c2802c5de4d180c8388fd7e4e1526dd987ea7fd",
             "eef74f80c8ce0163a24b295f0801e5e612fad5b6ae5c86ffcb3c96400d100035")
STATEMENT = "66c512644f58854ff8e75ad2e6621fee1b0df0a349d3808d0c2dc6e6a3e35dda"


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def audit(out: Path) -> None:
    install = out / "install"
    seal = digest(install / "checker/manifest.json")
    require(seal == (install / "seal").read_text().strip(), "seal mismatch")
    tools = dict(checker=seal, exporter=digest(install / "surface_ast_dump"), spock=digest(install / "spock"))
    runs, packets = set(), set()
    for case, contract, pins in (
        ("b0_safe", "vrai.b0-source/1", B0),
        ("b0_bad", "vrai.b0-source/1", B0),
        ("handshake/a", "vrai.handshake-source/1", HANDSHAKE),
        ("handshake/b", "vrai.handshake-source/1", HANDSHAKE),
        ("tcommit/a", TAG, None),
        ("tcommit/b", TAG, None),
        ("halt", "vrai.deadlock/1", None),
    ):
        if "/" in case:
            report = out / case / "report.json"
            proof = out / case / "proof"
            if contract == TAG:
                for name, pin in PINS.items():
                    require(digest(proof / name) == pin, f"{case}: drift in {name}")
                model = "three_rms"
            else:
                require(digest(proof / "statement.json") == STATEMENT, "handshake statement changed")
                model = "mc"
        else:
            model = case
            report = out / (case + ".json")
            proof = out / ("audit-" + case)
        result = json.loads(report.read_bytes())
        claim = result["claim"]
        identity = result["evidence"]["identity"]
        require(identity["tools"] == tools and claim["model"] == model and
                claim["contract"] == identity["certification"]["strategy"] == contract and
                claim["run"] == identity["invocation"] == result["invocation"] and
                claim["input"] == digest(proof / "rust-run.json") == result["order"]["packet_sha256"]
                == result["evidence"]["certification"]["receipt"], f"misbound {case}")
        runs.add(claim["run"])
        packets.add(claim["input"])
        if pins:
            actual = tuple(digest(proof / f"issuance-{kind}.json") for kind in ("constants", "imports"))
            require(actual == pins, f"{case}: signed inventory changed")
        print(case, contract, claim["input"], claim["result"], flush=True)
    require(len(runs) == len(packets) == 7, "reused invocation or packet")
    for model in ("one_proc", "two_procs"):
        source, code, _, _ = READY["MODELS"][model]
        ORDER["check"](install / "spock", source, model, code, False)


if __name__ == "__main__":
    audit(Path(sys.argv[1]).resolve())
