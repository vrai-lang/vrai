"""Fixture-only /2 gate. The original /1 proposal stays independently runnable."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "contract"
ROOT = HERE.parents[3]
OUT, LANE, LEAN, DUMP = map(Path, sys.argv[1:])
WORK = OUT / "contract-v2"
COMMON = WORK / "common"
TAG = "vrai.proof-source/2"


class Rejected(Exception):
    def __init__(self, module: str, log: str):
        self.module = module
        self.log = log
        super().__init__(f"{module}: {log[:900]}")


def build(d: Path, module: str, patch=None) -> None:
    # Reuse /1 verbatim except for the three versioned modules.
    src = HERE if module in {"ProofStatement", "ProofQuote", "ProofKernel"} else BASE
    file = src / f"{module}.lean"
    if module == "B0V1Inventory":
        file = HERE.parents[1] / "f0029/B0V1Inventory.lean"
    text = file.read_text()
    if patch and patch[0] == module:
        _, old, new = patch
        if text.count(old) != 1:
            raise ValueError(module)
        text = text.replace(old, new)
    (d / file.name).write_text(text)
    paths = [COMMON, OUT / "lib"]
    if d != COMMON:
        paths.insert(0, d)
    result = subprocess.run(
        [sys.executable, "-B", LANE, "--lean-path", ":".join(map(str, paths)), LEAN,
         "-j1", "-M4096", "-s65536", "-DwarningAsError=true", "-o",
         f"{module}.olean", f"./{file.name}"],
        cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (d / f"{module}.log").write_text(result.stdout)
    if result.returncode:
        raise Rejected(module, result.stdout)


def encode(obj: object) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def gate(d: Path, graph: str, model: str, swap=None, patch=None) -> None:
    packet = d / "packet.json"
    original = packet.read_bytes()
    for stage in ("ProofInput", "ProofAdmission", "ProofKernel", "ProofCapture",
                  "ProofVerify", "ProofAudit"):
        if stage == "ProofCapture" and swap:
            shutil.copyfile(WORK / swap / "packet.json", packet)
        build(d, stage, patch)
    if (d / "audit.ok").read_bytes() != b"verified sourceReading":
        raise ValueError("missing audit marker")
    for path in (d / "ProofAdmission.packet", d / "ProofCapture.packet", packet):
        if path.read_bytes() != original:
            raise ValueError("packet substitution")
    obj = json.loads(original)
    if (set(obj) != {"tag", "graph", "model", "binding"} or obj["tag"] != TAG
            or obj["graph"] != graph or obj["model"] != model
            or (d / "graph.json").read_text() != graph or (d / "model").read_text() != model):
        raise ValueError("input mismatch")
    receipt = {"packet": obj, "theorem": "ProofSource.Run.verified", "status": "safe"}
    tmp = d / "result.tmp"
    tmp.write_text(encode(receipt))
    tmp.rename(d / "verified.json")


def main() -> None:
    WORK.mkdir()
    COMMON.mkdir()
    shutil.copy(BASE / "statement.modules", COMMON)
    for module in ("ProofStatement", "ProofQuote", "B0V1Inventory", "ProofPolicy"):
        build(COMMON, module)
    inputs = {
        "clock": ("clock", "hc"),
        "handshake": ("handshake", "mc"),
        "interface": ("interface", "three_data"),
        "tcommit": ("tcommit", "three_rms"),
    }
    fixtures = {name: ((OUT / f"src/{file}.json").read_text(), model)
                for name, (file, model) in inputs.items()}
    fixtures["weak"] = (subprocess.check_output(
        [DUMP, str((BASE / "weak.spock").relative_to(ROOT))], cwd=ROOT, text=True), "weak")

    def case(name, subject, *, proposal=None, edit=None, swap=None, patch=None, reject=None):
        d = WORK / name
        d.mkdir()
        graph, model = fixtures[subject]
        (d / "graph.json").write_text(graph)
        (d / "model").write_text(model)
        packet = d / "packet.json"
        if proposal:
            shutil.copyfile(WORK / proposal / "packet.json", packet)
        else:
            build(d, "ProofPropose")
        if edit:
            obj = json.loads(packet.read_bytes())
            edit(obj)
            packet.write_text(encode(obj))
        try:
            gate(d, graph, model, swap, patch)
        except Rejected as err:
            if not reject or err.module != reject[0] or reject[1] not in err.log:
                raise
            status = "rejected"
            if name == "weak":
                build(d, "ProofWeak")
                status = "unresolved"
        else:
            if reject:
                raise RuntimeError(f"{name}: unexpected acceptance")
            status = "safe"
        if (d / "verified.json").exists() != (status == "safe"):
            raise RuntimeError(f"{name}: receipt mismatch")
        (d / "status").write_text(status)
        print(name, status, flush=True)

    for name in inputs:
        case(name, name)
    case("weak", "weak", reject=("ProofKernel", "error: omega could not prove the goal"))
    mismatch = ("ProofAdmission", "type mismatch")
    case("crossed", "clock", proposal="handshake", reject=mismatch)
    case("graph", "clock", proposal="clock",
         edit=lambda p: p.update(graph=fixtures["handshake"][0]), reject=mismatch)
    case("model", "clock", proposal="clock", edit=lambda p: p.update(model="hc2"), reject=mismatch)
    case("version", "clock", proposal="clock",
         edit=lambda p: p.update(tag="vrai.proof-source/1"), reject=mismatch)
    case("search", "clock", proposal="clock", edit=lambda p: p.update(search={}),
         reject=("ProofAdmission", "noncanonical packet"))

    def corrupt_map(binding: dict) -> None:
        binding["starts"][0][0]["table"]["entries"][1][1] = 2

    # A well-formed edit must reach the kernel equality, not fail JSON decoding.
    for name, subject, edit in [
        ("omitted", "clock", lambda b: b["starts"].pop()),
        ("slot", "clock", lambda b: b["slots"].clear()),
        ("range", "clock", lambda b: b["generated"][0].update(upper=13)),
        ("order", "weak", lambda b: b["predicates"].reverse()),
        ("deadlock", "handshake", lambda b: b.update(deadlock=False)),
        ("crossed-domain", "interface", lambda b: b["starts"][0][0]["atom"].update(domain="RM")),
        ("labels", "interface", lambda b: b["layout"][0]["atom"]["atoms"]["labels"].reverse()),
        ("start-order", "interface", lambda b: b["starts"].reverse()),
        ("atom-omitted", "interface", lambda b: b["starts"].pop()),
        ("map-domain", "tcommit", lambda b: b["layout"][0]["table"]["keys"].update(domain="Data")),
        ("constructors", "tcommit", lambda b: b["layout"][0]["table"]["constructors"].reverse()),
        ("missing-key", "tcommit", lambda b: b["starts"][0][0]["table"]["entries"].pop()),
        ("key-order", "tcommit", lambda b: b["starts"][0][0]["table"]["entries"].reverse()),
        ("corrupt-map", "tcommit", corrupt_map),
        ("variant", "tcommit", lambda b: b["starts"][0][0]["table"].update(variant="Other")),
    ]:
        case(name, subject, proposal=subject, edit=lambda p: edit(p["binding"]), reject=mismatch)
    case("swapped", "interface", proposal="interface", swap="tcommit",
         reject=("ProofVerify", "capture = Kernel.proposed"))

    for name, module, old, new, reason in [
        ("premise", "ProofVerify", "theorem sourceReading :",
         "theorem sourceReading (_ : ∀ p : TupleProof.Program, TupleProof.Obligations p) :",
         "statement module mismatch"),
        ("alias", "ProofVerify", "theorem sourceReading : Admitted original target capture",
         "def hidden := Admitted original target capture\ntheorem sourceReading : hidden",
         "statement module mismatch"),
        ("empty", "ProofAudit", "[``verified, ``sourceReading]", "[]", "incomplete root policy"),
        ("headline", "ProofVerify", "end ProofSource.Run",
         "theorem headline : True := trivial\nend ProofSource.Run", "premature headline"),
    ]:
        case(name, "clock", proposal="clock", patch=(module, old, new),
             reject=("ProofAudit", reason))


if __name__ == "__main__":
    main()
