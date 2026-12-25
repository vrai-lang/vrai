"""Check the integrated installer inputs, obsolete verdicts and focused Lean audit."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
B3 = ROOT / "formal/experimental/f0029"
FOUNDATION = ROOT / "ci/experimental/f0029"
PREVIOUS_EVAL = "6db1c69e39d4afed075d7417e7ba87b18e79d3616f785264c9d595d7c26115d2"


def pins(tmp: Path) -> None:
    pinned = runpy.run_path(str(FOUNDATION / "gate.py"))["pinned"]
    stage = runpy.run_path(str(B3 / "rust_search_stage.py"))
    manifest = (FOUNDATION / "sources.sha256").read_bytes()
    if (len(pinned()) != 364 or sha256(manifest).hexdigest() !=
            "a830e0bfbc3b675301b9063582ead20f1669ce83b3e7776886e9c0df7913fd59"):
        raise ValueError("unexpected foundation inventory")
    if (stage["PIN"] != "17fd38574f090c9bf956ffe5a0361ccca58cee261219fef5619cf711321041b3"
            or len(stage["sources"](tmp, tmp)) != 324):
        raise ValueError("unexpected consumer inventory")
    print("364 foundation inputs, 324 shared modules, both candidate pins match")

    name = "formal/SpockIR/SpockIR/Eval.lean"
    current = sha256((ROOT / name).read_bytes()).hexdigest()
    stale = tmp / "old.sha256"
    stale.write_text(manifest.decode().replace(current, PREVIOUS_EVAL))
    try:
        pinned(str(stale))
    except ValueError as exc:
        if str(exc) != f"source differs: {name}":
            raise
        print("stale evaluator pin rejected:", exc)
    else:
        raise ValueError("accepted stale evaluator pin")
    with (tmp / "src/SpockIR/Eval.lean").open("a") as source:
        source.write("\n")
    try:
        stage["reviewed"](tmp)
    except ValueError as exc:
        if not str(exc).startswith("reviewed consumer sources differ: "):
            raise
        print("stale aggregate pin rejected:", exc)
    else:
        raise ValueError("accepted modified consumer input")


def historical() -> None:
    withheld = runpy.run_path(str(B3 / "rust_search_readiness.py"))["require_withheld"]
    for fixture, model, code, kind in (("safe", "one_proc", 0, "closure"),
                                       ("violation", "two_procs", 1, "invariant")):
        path = ROOT / f"ci/baseline/fixtures/strict/real/{fixture}.json"
        report = json.loads(path.read_bytes())
        claim = report["claim"]
        if (report["exit"], claim["model"], claim["result"]["kind"]) != (code, model, kind):
            raise ValueError(f"wrong historical certificate for {model}")
        try:
            withheld(model, report)
        except ValueError as exc:
            if str(exc) != f"{model}: expected #608 refusal":
                raise
            print(f"{model}: obsolete {kind} certificate rejected")
        else:
            raise ValueError(f"accepted obsolete certificate for {model}")


def audit(work: Path) -> None:
    expected = re.findall(r"^#print axioms (\S+)$", (work / "Audit.lean").read_text(), re.M)
    output = (work / "axioms").read_text()
    reports = re.findall(
        r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output,
    )
    if len(set(expected)) != 36 or sorted(expected) != sorted(name for name, _ in reports):
        raise ValueError("incomplete or duplicate focused axiom reports")
    for name, raw in reports:
        if raw and {a.strip() for a in raw.split(",")} - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axioms for {name}: {raw}")
    print("36/36 focused endpoints, standard axioms only")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with TemporaryDirectory() as folder:
            pins(Path(folder))
        historical()
    else:
        audit(Path(sys.argv[1]))
