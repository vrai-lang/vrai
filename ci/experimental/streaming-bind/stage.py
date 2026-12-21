"""Test-only overlay for an archive of the #608 containment checkout."""
from hashlib import sha256
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
SOURCES = (
    "formal/Pipeline/Pipeline/Lowering/SimEn.lean",
    "formal/Pipeline/Pipeline/Lowering/SimS.lean",
    *(f"formal/SpockIR/SpockIR/{name}.lean" for name in
      ("BigStep", "Den", "Equivariant", "Eval", "Mono", "SymAgree", "SymEval")),
)
BASE = "4c97e1450983ddfae8ba9274fba1fd69d58e9147abb98f985260eab84cd38e45"
CANDIDATE = "17fd38574f090c9bf956ffe5a0361ccca58cee261219fef5619cf711321041b3"
FOUNDATION = "a830e0bfbc3b675301b9063582ead20f1669ce83b3e7776886e9c0df7913fd59"


def inventory(driver: Path) -> None:
    with TemporaryDirectory() as tmp:
        modules = runpy.run_path(str(driver))["sources"](Path(tmp), Path(tmp))
        if len(modules) != 324:
            raise ValueError("unexpected installed module inventory")


def stage(work: Path) -> None:
    if (work / ".git").exists() or work == ROOT:
        raise ValueError("expected a disposable git archive")
    manifest = work / "ci/experimental/f0029/sources.sha256"
    driver = work / "formal/experimental/f0029/rust_search_stage.py"
    inventory(driver)
    pins = manifest.read_text()
    for name in SOURCES:
        dst = work / name
        before = sha256(dst.read_bytes()).hexdigest()
        data = (ROOT / name).read_bytes()
        after = sha256(data).hexdigest()
        if before == after or pins.count(f"{before}  {name}\n") != 1:
            raise ValueError(f"unexpected baseline for {name}")
        pins = pins.replace(f"{before}  {name}\n", f"{after}  {name}\n")
        print(name, before, after, flush=True)
        dst.write_bytes(data)
    if sha256(pins.encode()).hexdigest() != FOUNDATION:
        raise ValueError("unexpected foundation change")
    manifest.write_text(pins)
    try:
        inventory(driver)
    except ValueError as exc:
        if str(exc) != f"reviewed consumer sources differ: {CANDIDATE}":
            raise
        print("stale installer pin rejected", flush=True)
    else:
        raise ValueError("stale installer pin accepted")
    code = driver.read_text()
    if code.count(BASE) != 1:
        raise ValueError("unexpected installer pin")
    driver.write_text(code.replace(BASE, CANDIDATE))
    inventory(driver)


if __name__ == "__main__":
    stage(Path(sys.argv[1]).resolve(strict=True))
