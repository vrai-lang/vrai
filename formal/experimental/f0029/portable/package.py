"""Distribute verifier sources from a trusted checkout, without a report."""

from hashlib import sha256
from pathlib import Path
import re
import sys

PILOT = Path(__file__).resolve().parent.parent
FORMAL = PILOT.parents[1]
sys.path.insert(0, str(PILOT))
from production import Family, FAMILIES

READER = ("PortableDigest", "PortableBase", "PortableInput", "PortableGraph", "PortableAudit", "Verify")
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import +([\w.]+)\s*$", re.MULTILINE)


def closure(family: Family) -> tuple[dict[str, Path], dict[str, Path]]:
    """Partition a trusted import closure at the first graph-dependent leaf."""
    aliases = dict(InductionSelect="DriverSelect", ParametricBase=family.induction + "Base",
                   ParametricStep=family.induction + "Step", **family.aliases)
    base: dict[str, Path] = {}
    proof: dict[str, Path] = {}
    visiting: set[str] = set()

    def visit(module: str) -> bool:
        if module in base or module in proof:
            return module in proof
        if module in visiting:
            raise ValueError(f"import cycle at {module}")
        visiting.add(module)
        package = module.split("/")[0]
        if package in {"Cert", "Composed", "Pipeline", "SpockIR", "Surface", "TypedTLA"}:
            path = FORMAL / package / (module + ".lean")
        else:
            path = PILOT / (aliases.get(module, module) + ".lean")
        depends = module == "InductionSelect"
        for name in IMPORT.findall(path.read_text()):
            if name.split(".")[0] not in {"Init", "Lean", "Std"}:
                depends |= visit(name.replace(".", "/"))
        visiting.remove(module)
        (proof if depends else base)[module] = path
        return depends

    visit("DriverUniversal")
    visit(family.checker)
    return base, proof


def sources(entry: str) -> tuple[dict[str, Path], dict[str, Path]]:
    """Use one topological base order for all reviewed families."""
    shared: dict[str, Path] = {}
    proofs = {}
    for name, family in FAMILIES.items():
        base, proofs[name] = closure(family)
        for module, path in base.items():
            if shared.setdefault(module, path) != path:
                raise ValueError(f"conflicting base module {module}")
    if shared.keys() & proofs[entry].keys():
        raise ValueError("graph-dependent source in shared base")
    return shared, proofs[entry]


def package(out: Path, name: str) -> None:
    base, proof = sources(name + ".spock")
    reader = Path(__file__).resolve().parent
    files = {module: reader / (module + ".lean") for module in READER}
    for module in ("ReviewedInput", "ReviewedEndpoints"):
        files[module] = reader / "policies" / name / (module + ".lean")
    out.mkdir(mode=0o700)
    inventory = []
    for module, path in (base | proof | files).items():
        data = path.read_bytes()
        dest = out / (module + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        inventory.append(f"{sha256(data).hexdigest()}  {module}.lean\n")
    for phase, modules in (("base", base), ("proof", proof)):
        (out / phase).write_text("".join(module + "\n" for module in modules))
        print(phase, len(modules))
    (out / "sources.sha256").write_text("".join(inventory))


if __name__ == "__main__":
    package(Path(sys.argv[1]), sys.argv[2])
