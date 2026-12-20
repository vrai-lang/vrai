"""Stage isolated kernel cost probes. No claims, manifests or installation."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
FRONT = HERE.parents[2] / "formal/experimental/f0029"
STAGE = runpy.run_path(str(FRONT / "rust_search_stage.py"))
require = STAGE["require"]


def probes(kernel: str) -> dict[str, str]:
    """Keep the installed quotation and the actual control statements in each process."""
    common, rest = kernel.split("theorem checked :")
    positive, rest = rest.split("-- Controls on")
    drop, rest = rest.split("theorem missingRow :")
    row, rest = rest.split("theorem missingPredicates :")
    predicates, _ = rest.split("#print axioms checked")
    terms = {
        "Positive": ("checked", "theorem checked :" + positive),
        "Missing": ("missingRow", "-- Controls on" + drop + "theorem missingRow :" + row),
        "Predicates": ("missingPredicates", "theorem missingPredicates :" + predicates),
    }
    code = (HERE / "RowCost.lean.in").read_text()
    for part in ("setup", "ir", "graph", "rows", "tree", "core", "source"):
        terms[part.capitalize()] = ("measured", code + f"""
theorem measured :
    (inspectPart .{part} capture.1 capture.2.1).toOption.isSome = true := by decide +kernel
""")
    return {"Cost" + name: common + body + "\n#print axioms " + thm +
            "\nend F0029.RustSearch.Kernel\n" for name, (thm, body) in terms.items()}


def stage(packet: Path, digest: str, out: Path) -> None:
    raw = packet.read_bytes()
    require(sha256(raw).hexdigest() == digest, "wrong packet digest")
    p = json.loads(raw)
    require(p["requested"]["model"] == "three_rms" and
            p["distinct"] == len(p["cover"]) == 34, "expected three_rms closure")
    out.mkdir(mode=0o700)
    edges = STAGE["sources"](out, out)
    shared = [name.replace(".", "/") for name in TopologicalSorter(edges).static_order()]
    (out / "shared.list").write_text("\n".join(shared) + "\n")
    checker = runpy.run_path(str(out / "rust_search_check.py"))
    base = "import RustSearchReadiness\n" + (out / "RustSearchKernel.lean").read_text()
    common, rest = base.split("theorem checked :")
    _, controls = rest.split("-- Controls on")
    chunked = "import RustSearchChunks\n" + common
    jobs = {"RustSearchReadiness": (out / "RustSearchReadiness.lean").read_text(),
            "RustSearchKernel": base + checker["ROWS"], **probes(base),
            "RustSearchChunks": (FRONT / "RustSearchChunks.lean").read_text(),
            "CostChunked": chunked + (HERE / "ChunkRows.lean.in").read_text() +
                           "\n-- Controls on" + controls + checker["ROWS"],
            "CostBoundary": chunked + (HERE / "ChunkControls.lean.in").read_text()}
    dest = out / "probes"
    dest.mkdir()
    (dest / "rust-run.json").write_bytes(raw)
    for name, source in jobs.items():
        (dest / (name + ".lean")).write_text(source)
    (out / "probes.list").write_text("\n".join(jobs) + "\n")
    print(f"{len(shared)} shared modules, {len(jobs)} guarded processes, packet {digest}")


if __name__ == "__main__":
    stage(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
