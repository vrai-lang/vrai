"""Private, pending-only handshake issuer. No installed selector or recording provider."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from typing import BinaryIO

import ops
from handshake import CONTRACT, select

HERE = Path(__file__).resolve().parent
F = HERE.parent / "f0029"


def source(module: str) -> bytes:
    if module == "RustSearchVerify":
        template = (F / "RustSearchVerify.lean").read_bytes()
        header = b"import InstanceRustInventory\n"
        if not template.startswith(header):
            raise ValueError("gate template changed")
        return b"import IssuerKernel\n" + template[len(header):]
    directory = F if module == "B0V1Inventory" else HERE
    return (directory / (module + ".lean")).read_bytes()


class Compiler:
    def __init__(self, library: Path, lane: Path, lean: Path):
        self.library, self.lane, self.lean = library, lane, lean
        self.pins = {m.stem + ".olean": m.object for m in ops.build.inventory()}
        self.loader = ops.build.pinned(ops.build.LOADER, ops.build.BOOTSTRAP).decode()
        ops.build.check_tree(library, self.pins)

    def compile(self, work: Path, module: str, log: BinaryIO | None = None) -> None:
        ops.build.check_tools(self.lane, self.lean)
        if ":" in str(work) or ":" in str(self.library):
            raise ValueError("unexpected search path")
        filename = module + ".lean"
        (work / filename).write_bytes(source(module))
        print("checking", module, flush=True)
        subprocess.run([Path(sys.executable).resolve(), "-IBS", "-c", self.loader,
                        self.lane, ops.build.LANE, ops.build.GUARD, "--lean-path",
                        f"{work}:{self.library}", self.lean, "-j1", "-M16384", "-s65536",
                        "-DwarningAsError=true", "-o", module + ".olean", filename],
                       cwd=work, check=True, stdout=log, stderr=subprocess.STDOUT if log else None)


def issue(compiler: Compiler, exporter: Path, folder: Path, digest: str,
          contract: str, work: Path) -> None:
    # The digest comes from the independent Rust test transcript, never from the packet.
    graph = ops.preflight(exporter, ops.MODULES + ("Crossing",))
    files = ops.captured(folder, graph, digest)
    run = select(files["rust-run.json"], files["expected.json"], digest, contract)
    work.mkdir(mode=0o700)
    files["graph.json"] = graph
    files["issuer-policy.json"] = (HERE / "issuer-policy.json").read_bytes()
    for name, data in files.items():
        (work / name).write_bytes(data)
    for module in (*ops.MODULES, "Crossing", "B0V1Inventory", "IssuerStatement",
                   "IssuerData", "IssuerKernel", "RustSearchVerify", "IssuerAudit"):
        compiler.compile(work, module)
    answer = json.loads((work / "verified.json").read_bytes())
    if answer != dict(contract=CONTRACT, model="mc", run=run,
                      result=dict(kind="closure", entries=4)):
        raise ValueError("wrong issuing response")
    ops.build.check_tree(compiler.library, compiler.pins)
    for name, data in files.items():
        origin = HERE if name == "issuer-policy.json" else folder
        if (work / name).read_bytes() != data or (
                name != "graph.json" and (origin / name).read_bytes() != data):
            raise ValueError(f"input changed during proof: {name}")
    ops.build.pinned(ops.SPEC, ops.SOURCE)
    receipt = dict(answer, input=digest, schema="vrai.handshake-prototype/1", status="pending")
    with (work / "prototype.json").open("x") as target:
        json.dump(receipt, target, sort_keys=True)
    print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("exporter", "library", "lane", "lean", "folder", "work"):
        parser.add_argument(name, type=lambda p: Path(p).absolute())
    parser.add_argument("digest")
    parser.add_argument("contract", choices=[CONTRACT])
    args = parser.parse_args()
    issue(Compiler(args.library, args.lane, args.lean), args.exporter, args.folder,
          args.digest, args.contract, args.work)
