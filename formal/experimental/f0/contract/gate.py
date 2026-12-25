"""Private fixture gate. Inputs are local AST exports, never executable proof text."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT, LANE, LEAN, DUMP = map(Path, sys.argv[1:])
WORK = OUT / "contract"
COMMON = WORK / "common"


class Rejected(Exception):
    def __init__(self, module, log):
        self.module = module
        self.log = log
        super().__init__(f"{module}: {log[:800]}")


def compile_module(directory, module):
    if not (directory / f"{module}.lean").exists():
        shutil.copyfile(HERE / f"{module}.lean", directory / f"{module}.lean")
    paths = [directory, COMMON, OUT / "lib"] if directory != COMMON else [COMMON, OUT / "lib"]
    result = subprocess.run(
        [sys.executable, "-B", LANE, "--lean-path", ":".join(map(str, paths)), LEAN,
         "-j1", "-M4096", "-s65536", "-DwarningAsError=true", "-o",
         f"{module}.olean", f"./{module}.lean"],
        cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (directory / f"{module}.log").write_text(result.stdout)
    if result.returncode:
        raise Rejected(module, result.stdout)


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def gate(d, graph, model, *, between_reads=None):
    # The caller fixes the original independently of the proposed packet.
    (d / "graph.json").write_text(graph)
    (d / "model").write_text(model)
    compile_module(d, "ProofInput")
    path = d / "packet.json"
    first = path.read_text()
    compile_module(d, "ProofAdmission")
    try:
        compile_module(d, "ProofKernel")
    except Rejected as err:
        if "error: omega could not prove the goal" in err.log:
            return "unresolved"
        raise

    if between_reads:
        between_reads(path)
    compile_module(d, "ProofCapture")
    compile_module(d, "ProofVerify")
    compile_module(d, "ProofAudit")
    if (d / "audit.ok").read_text() != "verified sourceReading":
        raise ValueError("missing successful audit")
    packet = json.loads(first)
    if (path.read_text() != first or packet["graph"] != graph or packet["model"] != model
            or packet["tag"] != "vrai.proof-source/1"
            or set(packet) != {"graph", "model", "tag", "binding"}):
        raise ValueError("packet identity changed")
    # Only this point can publish. The object carries the exact audited input.
    result = {"packet": packet, "theorem": "ProofSource.Run.verified", "status": "safe"}
    tmp = d / "result.tmp"
    tmp.write_text(encode(result))
    tmp.rename(d / "verified.json")
    return "safe"


def run_case(name, inputs, *, proposal=None, edit=None, between_reads=None,
             change=None, reject=None, expected="safe"):
    graph, model = inputs
    d = WORK / name
    d.mkdir()
    path = d / "packet.json"
    if proposal is None:
        (d / "graph.json").write_text(graph)
        (d / "model").write_text(model)
        compile_module(d, "ProofPropose")
    else:
        shutil.copyfile(WORK / proposal / "packet.json", path)
    if edit:
        packet = json.loads(path.read_text())
        edit(packet)
        path.write_text(encode(packet))
    if change:
        module, old, new = change
        src = (HERE / module).read_text()
        if src.count(old) != 1:
            raise ValueError(module)
        (d / module).write_text(src.replace(old, new))
    try:
        status = gate(d, graph, model, between_reads=between_reads)
    except Rejected as err:
        if not reject or err.module != reject[0] or reject[1] not in err.log:
            raise
        status = "rejected"
    if status != ("rejected" if reject else expected):
        raise RuntimeError(f"{name}: unexpected {status}")
    if (d / "verified.json").exists() != (status == "safe"):
        raise RuntimeError(f"{name}: receipt mismatch")
    if status == "unresolved":
        compile_module(d, "ProofWeak")
    (d / "status").write_text(status)
    print(name, status, flush=True)


def main():
    WORK.mkdir()
    COMMON.mkdir()
    shutil.copy(HERE / "statement.modules", COMMON)
    shutil.copy(HERE.parents[1] / "f0029/B0V1Inventory.lean", COMMON)
    for module in ("ProofStatement", "ProofQuote", "B0V1Inventory", "ProofPolicy"):
        compile_module(COMMON, module)
    clock = ((OUT / "src/clock.json").read_text(), "hc")
    handshake = ((OUT / "src/handshake.json").read_text(), "mc")
    weak = (subprocess.check_output([DUMP, "formal/experimental/f0/contract/weak.spock"],
                                    cwd=ROOT, text=True), "weak")
    run_case("clock", clock)
    run_case("handshake", handshake)
    run_case("weak", weak, expected="unresolved")

    mismatch = ("ProofAdmission", "type mismatch")
    run_case("crossed", clock, proposal="handshake", reject=mismatch)
    run_case("graph", clock, proposal="clock",
             edit=lambda p: p.update(graph=handshake[0]), reject=mismatch)
    run_case("model", clock, proposal="clock",
             edit=lambda p: p.update(model="hc2"), reject=mismatch)
    run_case("version", clock, proposal="clock",
             edit=lambda p: p.update(tag="vrai.proof-source/2"), reject=mismatch)
    run_case("omitted", clock, proposal="clock", edit=lambda p: p["binding"]["starts"].pop(),
             reject=mismatch)
    run_case("slot", clock, proposal="clock", edit=lambda p: p["binding"]["slots"].clear(),
             reject=mismatch)
    run_case("range", clock, proposal="clock",
             edit=lambda p: p["binding"]["generated"][0].update(upper=13), reject=mismatch)
    run_case("order", weak, proposal="weak", edit=lambda p: p["binding"]["predicates"].reverse(),
             reject=mismatch)
    run_case("deadlock", handshake, proposal="handshake",
             edit=lambda p: p["binding"].update(deadlock=False), reject=mismatch)
    run_case("search", clock, proposal="clock", edit=lambda p: p.update(search={}),
             reject=("ProofAdmission", "noncanonical packet"))
    run_case("swapped", clock, proposal="clock",
             between_reads=lambda path: shutil.copyfile(WORK / "handshake/packet.json", path),
             reject=("ProofVerify", "capture = Kernel.proposed"))

    # Exercise the actual receipt path with deliberately invalid scratch modules.
    run_case("premise", clock, proposal="clock",
             change=("ProofVerify.lean", "theorem sourceReading :",
                     "theorem sourceReading (_ : ∀ p : TupleProof.Program, TupleProof.Obligations p) :"),
             reject=("ProofAudit", "statement module mismatch"))
    run_case("alias", clock, proposal="clock",
             change=("ProofVerify.lean", "theorem sourceReading : Admitted original target capture",
                     "def hidden := Admitted original target capture\n"
                     "theorem sourceReading : hidden"),
             reject=("ProofAudit", "statement module mismatch"))
    run_case("empty", clock, proposal="clock",
             change=("ProofAudit.lean", "[``verified, ``sourceReading]", "[]"),
             reject=("ProofAudit", "incomplete root policy"))
    run_case("headline", clock, proposal="clock",
             change=("ProofVerify.lean", "end ProofSource.Run",
                     "theorem headline : True := trivial\nend ProofSource.Run"),
             reject=("ProofAudit", "premature headline"))


if __name__ == "__main__":
    main()
