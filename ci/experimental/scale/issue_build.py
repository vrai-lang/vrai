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
PROFILE = "70e748db67b07386d26b7604bcebc2dddcebb7c9add3dbebabf4802ac9e4365c"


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
    for name, text in rotation.library().items():
        deps = re.findall(r"^import ([\w.]+)$", text, re.M)
        lib[name] = sorted({d for d in deps if d.split(".")[0] not in {"Lean", "Std", "Init"}})
        if name in base or not set(lib[name]) <= base.keys() | lib.keys():
            raise ValueError(f"unexpected shared inputs to {name}")
        with (work / "src" / (name + ".lean")).open("x") as f:
            f.write(text)
    # Extract quotation/ordinary checking from the pinned kernel before replacing it.
    static = rotation.static(front)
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
