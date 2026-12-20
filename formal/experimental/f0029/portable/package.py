"""Build the verifier distribution from a trusted source checkout, without a report."""

from hashlib import sha256
from pathlib import Path
import re
import sys


PILOT = Path(__file__).resolve().parent.parent
FORMAL = PILOT.parents[1]
ALIASES = {
    "InductionSelect": "DriverSelect",
    "ParametricBase": "RecordBase",
    "ParametricStep": "RecordStep",
    "FamilyTail": "FamilyPublishStep",
    "FamilyInstance": "FamilyNoTypeCheck",
    "FamilyColumn": "FamilySetColumn",
    "FamilyChecks": "FamilyAbsent",
}
READER = ("PortableDigest", "PortableBase", "PortableInput", "PublishInput", "PortablePublish",
          "PortableGraph", "PortableAudit", "PublishAudit")
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import +([\w.]+)\s*$", re.MULTILINE)


def source(module: str) -> Path:
    if module in READER:
        return PILOT / "portable" / (module + ".lean")
    package = module.split("/")[0]
    if package in {"Cert", "Composed", "Pipeline", "SpockIR", "Surface", "TypedTLA"}:
        return FORMAL / package / (module + ".lean")
    return PILOT / (ALIASES.get(module, module) + ".lean")


def package(out: Path) -> None:
    """Partition the trusted import closure at the first graph-dependent leaf."""
    out.mkdir(mode=0o700)
    dynamic: dict[str, bool] = {}
    visiting: set[str] = set()
    inventory = []

    def visit(module: str) -> bool:
        if module in dynamic:
            return dynamic[module]
        if module in visiting:
            raise ValueError(f"import cycle at {module}")
        visiting.add(module)
        data = source(module).read_bytes()
        depends = module == "InductionSelect"
        for name in IMPORT.findall(data.decode()):
            if name.split(".")[0] not in {"Init", "Lean", "Std"}:
                depends |= visit(name.replace(".", "/"))
        visiting.remove(module)
        dest = out / (module + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        inventory.append(f"{sha256(data).hexdigest()}  {module}.lean\n")
        dynamic[module] = depends
        return depends

    visit("PortablePublish")
    visit("PublishAudit")
    for name in READER:
        del dynamic[name]
    for phase, dependent in (("base", False), ("proof", True)):
        names = [name for name, flag in dynamic.items() if flag == dependent]
        if not names:
            raise ValueError(f"empty {phase} closure")
        (out / phase).write_text("".join(name + "\n" for name in names))
        print(phase, len(names))
    (out / "sources.sha256").write_text("".join(inventory))


if __name__ == "__main__":
    package(Path(sys.argv[1]))
