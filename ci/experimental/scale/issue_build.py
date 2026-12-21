"""Compose the scale proof with the sealed source installer in a disposable archive."""
import json
from pathlib import Path
import re
import runpy
import shutil
import sys

import column_build
from column_build import once, pinned
import chunk_plan
import issue
import rotation

ROOT = Path(__file__).resolve().parent
CHECKER = "dbd5971805bb7d0d46245aac232399e9324ef68d5af1064e5fe3c91629859f38"
PROFILE = "f3f853e1dd06a57ade0fd37d15e285303a6a991824ca31a88f30559103fad0f4"


def agreement(src: Path) -> str:
    """Recompile the pinned source semantics proofs without the legacy core imports.

    The full B0Complete imports production translation, which cannot be in
    the issuing closure. Both the inputs and this projection are sealed.
    """
    def section(name: str, start: str, stop: str) -> str:
        text = (src / f"B0{name}.lean").read_text()
        if text.count(start) != 1 or text.count(stop) != 1:
            raise ValueError(f"ambiguous source proof boundary in B0{name}")
        return text[text.index(start):text.index(stop, text.index(start))]

    proof = ["import B0V1Packet", "namespace F0029.B0", "open Surface Rules",
             "set_option Elab.async false",
             section("Guarantee", "def sourceEncode ", "/-- Equalities of full outcomes"),
             section("Guarantee", "def SourceAgrees ", "structure Preserves "),
             "variable {f : FnItem} {fs : List Ident} {e : Expr} {assign : Fields}",
             section("BodyForms", "theorem predicate_read ", "structure Supplied "),
             section("BodyForms", "theorem initial_read ", "theorem Declared.methods_ok "),
             section("BodyModel", "theorem Across.back ", "theorem Declared.installed "),
             section("Front", "variable {g : Graph}", "theorem Declared.model "),
             "end F0029.B0"]
    parent = "Core"
    for name in ("Inspect", "SemRequests", "SemFrame", "SemExpr", "SemWrites", "SemLoad"):
        text = (src / f"B0{name}.lean").read_text()
        proof.append(once(text, f"import B0{parent}\n", ""))
        parent = name
    proof.extend([section("Complete", "namespace F0029.B0", "theorem source_evaluation "),
                  section("Safety", "private def verdicts ", "open SourceSem in\ntheorem source_reachable "),
                  "run_cmd Induction.audit ``source_agrees", "#print axioms source_agrees",
                  "#print axioms diagnose_iff", "end F0029.B0"])
    return "\n".join(proof) + "\n"


def provider(text: str) -> str:
    """Retain the exact reply writer and compiled import comparison. No retry path."""
    def between(a: str, b: str) -> str:
        return text[text.index(a):text.index(b)]
    prefix = text[:text.index("RECORDING_CONTRACT =")]
    if "SOURCE_PROFILE = True" not in prefix:
        raise ValueError("expected B0 profile")
    main = text[text.index("def main()"):]
    return (prefix + between("def require(", "def proof_route(")
            + between("def compiled_imports(", "def check(")
            + once(main, "result = (versioned if SOURCE_PROFILE else verify)(Path(folder), data)",
                   """from contextlib import redirect_stdout
        sys.path.insert(0, str(SOURCE))
        import issue
        with redirect_stdout(sys.stderr):
            result = issue.prove(HERE, Path(folder), data, compiled_imports)"""))


def extend(work: Path, base: dict[str, list[str]]) -> tuple[dict[str, list[str]], str]:
    front = work / "front/source"
    manifest = front / "plan.json"
    spec = json.loads(manifest.read_bytes())
    lib = {}
    folder = rotation.SCALE / "b0"
    library = dict(rotation.library(), ScaleAgreement=agreement(work / "src"),
                   SourceColumns=(folder / "SourceColumns.lean").read_text())
    for name, text in library.items():
        deps = re.findall(r"^import ([\w.]+)$", text, re.M)
        lib[name] = sorted({d for d in deps if d.split(".")[0] not in {"Lean", "Std", "Init"}})
        if name in base or not set(lib[name]) <= base.keys() | lib.keys():
            raise ValueError(f"unexpected shared inputs to {name}")
        with (work / "src" / (name + ".lean")).open("x") as f:
            f.write(text)
    # Extract quotation/ordinary checking from the pinned kernel before replacing it.
    static = rotation.static(front)
    static["ColumnPlan"] = (folder / "ColumnPlan.lean").read_text()
    for name, text in static.items():
        (front / (name + ".lean")).write_text(text)
    for file in ("issue.py", "chunk_plan.py", "process_budget.py"):
        shutil.copyfile(ROOT / file, front / file)
    chunk_plan.extended(spec["verified"], {**static, **issue.dynamic(2)}, lib)
    manifest.write_text(json.dumps(dict(spec, library=lib, static=sorted(static)), sort_keys=True))
    driver = work / "rust_search_check.py"
    driver.write_text(provider(driver.read_text()))
    return {**base, **lib}, PROFILE


def prepare(out: Path) -> dict:
    column_build.specialize(out)
    repo = out / "repo"
    # Only forward measurements already collected by the CLI on stderr.
    checker = repo / "spock/crates/spock/src/certified_strict/search/checker.rs"
    marker = "let log = String::from_utf8_lossy(&output.stderr);"
    checker.write_text(once(pinned(checker, CHECKER), marker, marker + '\n        eprintln!("{log}");'))
    stage = repo / "formal/experimental/f0029/rust_search_stage.py"
    point = "            edges = source_profile(work, edges)"
    stage.write_text(once(stage.read_text(), point, point + """
            edges, pin = scale_extend(work, edges)
            reviewed(work, pin)"""))
    return runpy.run_path(str(stage), init_globals={"scale_extend": extend})


if __name__ == "__main__":
    out = Path(sys.argv[1])
    builder = prepare(out)
    builder["install"](out / "install", source=True)
