"""Exercise one fresh installed transaction per selection, then attack retained packets."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Iterator

HERE = Path(__file__).resolve().parent
FRONT = HERE.parent / "f0029"
B3 = runpy.run_path(str(FRONT / "rust_search_readiness.py"))
require = B3["require"]
SOURCE = HERE.parent / "semantics/fixtures/write_read.spock"
B3["MODELS"].update(tail=(SOURCE, 0, 13, "State::read_back"),
                    zero=(SOURCE, 12, 0, "State::read_back"))


def attacks(packets: Path) -> Iterator[tuple[str, dict, str]]:
    def packet(name: str) -> dict:
        return json.loads((packets / name / "rust-run.json").read_bytes())

    tail, zero = packet("tail"), packet("zero")
    p = deepcopy(tail)
    models = [item["Model"] for item in p["graph"]["files"][0]["ast"]["items"] if "Model" in item]
    model, = [m for m in models if m["name"]["text"] == "tail"]
    target = model["entries"][1]["Type"]["target"]["kind"]["Path"][0]["segments"][0]
    require(target["text"] == "Tail", "unexpected handler")
    target["text"] = "Zero"
    yield "substituted handler", deepcopy(p), "unsupported handler selection"
    # The trait is still present. Absence of the binding does not mean plain.
    del model["entries"][1]
    yield "no cross-route fallback", p, "no unique route"

    p = deepcopy(zero)
    p["program"]["model"]["span"]["hi"] -= 1
    yield "extra model site", p, "declaration site mismatch"
    p = deepcopy(tail)
    p["program"]["fns"][0]["locals"][0]["span"]["lo"] += 1
    yield "extra local site", p, "declaration site mismatch"
    p = deepcopy(tail)
    p["requests"][0]["key"]["origin"]["setting"]["site"]["hi"] -= 1
    yield "declaration span", p, "published request mismatch"
    p = deepcopy(zero)
    p["requests"][0]["key"]["origin"]["setting"]["position"] = 1
    yield "wrong request position", p, "request slot mismatch"
    p = deepcopy(zero)
    p["program"]["model"]["invariants"].insert(0, 0)
    yield "shifted physical slot", p, "request slot mismatch"
    p = deepcopy(tail)
    append, = [a for a in p["program"]["actions"] if a["name"] == "Tail::append"]
    field, = append["body"]["Yield"]["kind"]["Struct"][1]
    require(field["kind"] == {"Local": 1}, "unexpected append")
    field["kind"] = {"Int": 7}
    yield "changed operation", p, "lowering mismatch"
    p = deepcopy(tail)
    p["cover"].pop()
    p["distinct"] -= 1
    yield "missing successor", p, "closure refused"
    p = deepcopy(zero)
    p["rows"].reverse()
    yield "reversed trace", p, "keyed admission refused"
    p = deepcopy(zero)
    p["name"] = "State::other"
    yield "fabricated diagnosis", p, "named replay refused"
    p = deepcopy(tail)
    p["cover"].append(p["cover"][0])
    p["distinct"] += 1
    yield "duplicate row", p, "invalid cover count or duplicates"
    p = deepcopy(zero)
    p["schema"] = "invalid"
    yield "malformed evidence", p, "invalid wire record"


def refuse(install: Path, packets: Path) -> None:
    checker = install / "checker"
    python = json.loads((checker / "manifest.json").read_bytes())["python"]
    cases = list(attacks(packets))
    require(len(cases) == len({json.dumps(x, sort_keys=True) for _, x, _ in cases}) == 13,
            "missing or repeated corruption input")
    for label, packet, why in cases:
        with TemporaryDirectory(dir=install.parent) as tmp:
            path = Path(tmp)
            (path / "rust-run.json").write_text(json.dumps(packet))
            run = subprocess.run([python, "-I", "-B", checker / "rust_search_check.py"],
                                 cwd=path, capture_output=True, timeout=1200,
                                 env={"PATH": "/usr/bin:/bin:/usr/sbin:/sbin"})
            require(run.returncode == 1 and not run.stdout and not (path / "claim.json").exists()
                    and b"ReadBackSelect exit 1:" in run.stderr and ("error: " + why).encode() in run.stderr
                    and b"RustSearchReadiness" not in run.stderr,
                    f"{label}: unexpected response {run.stderr[-1500:]!r}")
            print(f"rejected {label}: {why}", flush=True)


def sealed(install: Path) -> None:
    path = install / "checker/manifest.json"
    manifest = json.loads(path.read_bytes())
    pin = runpy.run_path(str(HERE / "installation.py"))["PIN"]
    require((path.parent / "sources.sha256").read_text() == pin + "\n", "wrong checker profile")
    require(sha256(path.read_bytes()).hexdigest() == (install / "seal").read_text().strip(),
            "sidecar differs from CLI manifest")
    for file, digest in manifest["hashes"].items():
        leaf = path.parent / file
        require(not leaf.is_symlink() and sha256(leaf.read_bytes()).hexdigest() == digest,
                f"damaged installation: {leaf}")


def damaged(install: Path) -> None:
    for name in ("front/keyed/dispatch.py", "front/keyed/zero/RustSearchVerify.lean",
                 "modules/ReadBackContract.olean"):
        with TemporaryDirectory(dir=install.parent) as tmp:
            dst = Path(tmp) / "damaged"
            shutil.copytree(install, dst, copy_function=os.link)
            leaf = dst / "checker" / name
            leaf.unlink()
            if name.endswith("dispatch.py"):
                # Try to turn a keyed installation into the plain profile,
                # including a locally consistent manifest and sidecar seal.
                manifest = dst / "checker/manifest.json"
                data = json.loads(manifest.read_bytes())
                del data["hashes"][name]
                manifest.unlink()
                manifest.write_text(json.dumps(data, sort_keys=True))
                (dst / "seal").unlink()
                (dst / "seal").write_text(sha256(manifest.read_bytes()).hexdigest() + "\n")
                expected = "checker manifest differs from installed CLI"
            else:
                leaf.write_bytes(b"substituted")
                expected = f"checker input changed: {name}"
            result = B3["failed"](dst, "zero")
            require(result["engine"] is None and expected in result["error"],
                    f"unexpected {name} control: {result}")
            print(f"rejected {name} damage before search: {expected}", flush=True)


def accept(install: Path, packets: Path) -> None:
    reports = install.parent / "reports"
    reports.mkdir()
    sealed(install)
    B3["readiness"](install, reports, replay_states={"two_procs": 5, "zero": 2})
    raw = json.loads((reports / "zero.json").read_bytes())["engine"]["report"]
    start, end = raw["trace"]
    require(raw["distinct"] == 2 and start["state"]["round"] == 0 and
            start["state"]["got"] == start["state"]["want"] == 0 and
            end["state"]["round"] == end["state"]["want"] == 1 and end["state"]["got"] == 0,
            "not the chronological write/read counterexample")
    refuse(install, packets)
    damaged(install)
    sealed(install)


if __name__ == "__main__":
    accept(*(Path(s).resolve(strict=True) for s in sys.argv[1:]))
