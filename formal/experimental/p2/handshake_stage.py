"""Extend a sealed B0 installation in a fresh directory, before compiling the CLI."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

import ops
from handshake import SIGNED
from issuer import Compiler, F, HERE, source

LEAVES = ("Crossing", "IssuerData", "IssuerKernel", "RustSearchVerify", "IssuerAudit")


def signed(path: Path) -> bytes:
    return subprocess.check_output(["git", "show", f"{SIGNED}:{path.relative_to(ops.ROOT)}"],
                                   cwd=ops.ROOT)


def stage(base: Path, library: Path, lane: Path, out: Path) -> None:
    root = out / "install"
    root.mkdir(mode=0o700)
    checker = root / "checker"
    shutil.copytree(base / "checker", checker, symlinks=True)
    manifest = checker / "manifest.json"
    doc = json.loads(ops.build.pinned(manifest, (base / "seal").read_text().strip()))
    if not doc["source_profile"]:
        raise ValueError("need a sealed B0 source profile")
    for path, pin in doc["hashes"].items():
        ops.build.pinned(checker / path, pin)
    lean = Path((checker / "tools").read_text().strip())
    compiler = Compiler(library, lane, lean)
    exporter = root / "surface_ast_dump"
    shutil.copyfile(base / "surface_ast_dump", exporter)
    exporter.chmod(0o700)
    graph = ops.preflight(exporter, ops.MODULES + ("Crossing",))
    # The unexpanded IR is only Crossing's negative #608 control.
    order = runpy.run_path(str(F / "rust_search_order.py"))
    _, original = order["execute"](base / "spock", ops.SPEC, "mc", 0)
    home = checker / "handshake"
    home.mkdir()
    (home / "original.json").write_text(json.dumps(dict(program=original)))
    shutil.copyfile(HERE / "handshake-policy.json", home / "issuer-policy.json")
    shutil.copyfile(HERE / "handshake.py", home / "handshake.py")
    lib = home / "lib"
    shutil.copytree(library, lib)
    ops.build.check_tree(lib, compiler.pins)
    work = out / "static"
    work.mkdir()
    (work / "graph.json").write_bytes(graph)
    static = (*ops.MODULES, "B0V1Inventory", "IssuerStatement")
    for module in (*static, *LEAVES):
        filename = module + ".lean"
        path = (F if module in ("RustSearchVerify", "B0V1Inventory") else HERE) / filename
        old, new = signed(path), path.read_bytes()
        if module == "IssuerAudit":
            # Keep the statement walk and module allowlist at the reviewed revision.
            old, new = (s.split(b"#print axioms verified")[0] for s in (old, new))
        if old != new:
            raise ValueError(f"outside #577 sign-off: {module}")
        if module in static:
            compiler.compile(work, module)
            shutil.copyfile(work / (module + ".olean"), lib / (module + ".olean"))
        else:
            (home / filename).write_bytes(source(module))
    for path in home.rglob("*"):
        if path.is_file():
            doc["hashes"][str(path.relative_to(checker))] = sha256(path.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
    seal = sha256(manifest.read_bytes()).hexdigest()
    (root / "seal").write_text(seal + "\n")
    (root / "build.txt").write_text(f"handshake statement {SIGNED}\nchecker {seal}\n")
    print("handshake seal", seal)


if __name__ == "__main__":
    stage(*(Path(arg).absolute() for arg in sys.argv[1:]))
