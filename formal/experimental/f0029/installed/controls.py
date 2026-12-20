"""Compare installed sources with CP24, then isolate a negative test driver."""
import json
from pathlib import Path
import shutil
import sys

from cohort_induction import installed_tools
from cohort_sources import git
from driver import PRODUCTION_LEAVES, distinct, encode, require
from installed.package import ORIGINAL, source


def controls(drivers: Path, retained: list[Path]) -> None:
    driver = drivers / "production"
    proof = driver / "proof-only"
    production = proof / "production"
    require(len(retained) == 2, "expected both CP24 proof trees")
    for root in retained:
        replay = json.loads((root / "first.json").read_bytes(), object_pairs_hook=distinct)
        require(replay["sha"] == ORIGINAL and replay["exit"] == 0,
                "not a passed frozen replay")
        order = [leaf["name"] for leaf in replay["leaves"]]
        require(order[order.index("FamilyTemplate"):-2] == PRODUCTION_LEAVES[:-1],
                "production driver differs from frozen derivation order")
        for name in PRODUCTION_LEAVES[:-1]:
            file = name + ".lean"
            require((root / "production" / file).read_bytes() == source(name, original=True)
                    and (production / file).read_bytes() == source(name),
                    f"changed production source {file}")
        for name in order[:order.index("FamilyTemplate")]:
            file = name + ".lean"
            original = {"InductionSelect": "DriverSelect", "ParametricStep": "RecordStep",
                        "ParametricBase": "RecordBase"}.get(name, name) + ".lean"
            past = (root / "family" / file).read_bytes()
            current = (proof / original).read_bytes()
            if name == "ParametricStep":
                path = "formal/experimental/f0029/RecordStep.lean"
                require(past == git("show", f"{ORIGINAL}:{path}") and current == git("show", f"HEAD:{path}"),
                        "changed record step template")
                continue
            require(current == past,
                    f"changed structural source {file}")

    add_broken(drivers)
    print("PASS original and repaired templates match their pins, realization mutation changes pins")


def add_broken(drivers: Path) -> None:
    """Keep the same realization mutation across installed driver gates."""
    broken = drivers / "broken"
    shutil.copytree(drivers / "production", broken, symlinks=True)
    before = installed_tools(broken)
    path = broken / "proof-only/production/ReceiptRealized.lean"
    body = path.read_text()
    final = "  kernel_rfl\n"
    require(body.count(final) == 1, "ambiguous realization proof")
    # Force the model equality through an intermediate with inverted
    # deadlock policy. This leaves structural induction and the source intact.
    path.write_text(body.replace(final, "  apply Eq.trans (b := {candidate n with deadlock := "
                                 "!(candidate n).deadlock}) <;> kernel_rfl\n"))
    pins = {name: installed_tools(drivers / name) for name in ("structural", "production", "broken")}
    # Pins include paths. Compare the same installation before and after a
    # one-file change, independently of the installation directory name.
    require(before["checker"] != pins["broken"]["checker"],
            "realization template not bound to checker identity")
    with (drivers / "tools.json").open("xb") as stream:
        stream.write(encode(pins))


if __name__ == "__main__":
    controls(Path(sys.argv[1]), [Path(x) for x in sys.argv[2:]])
