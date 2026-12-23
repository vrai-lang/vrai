"""Rebuild the private F0029 scalar library from the reviewed Git objects."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
B0 = "cd26ecc945029b9f5f5d86f511768581bd6c6051"
PROVIDER = "02cabdba38586cd56664026cc72b27af21a72d19"
LOCK = "742113a544325f80f9c1a05a05a3b4069120164225de5b916097126c09c73caf"
LIBRARY = "50f7d26860232f6ae48180fff3e791d59ea6192710a3418dd92e7b762cbce234"
LEAVES = {
    "B1Provider.lean": "9f056cc194eb4f55a796ae539860eb87ee3fddf057b01e2ac5ec316b27751edf",
    "B1Emit.lean": "a09af27abd2fbdf78d6a2e6ec4648d2b3d3ea136b0a6c4b0b11b3f44c8799b11",
}
COMPILER = "c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de"
LANE = "a28e3f6e12feb35da4a1e562271073f93c8074f1b8cb052363d4b65cd4d03a27"
GUARD = "237a7199ad051b73d93cb6789884708390d42f640e1a23941f4be64de9ab97cb"
BOOTSTRAP = "99d6c0db8530cf9f522b103820719bccc6632e370e8271635c69e59301b68255"
LOADER = HERE.parents[2] / "spock/crates/spock/src/certified_strict/search/checker/guard_source.py"


def checked(data: bytes, pin: str, name: str) -> bytes:
    actual = sha256(data).hexdigest()
    if actual != pin:
        raise ValueError(f"{name}: expected {pin}, got {actual}")
    return data


def pinned(path: Path, pin: str) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or indirect input: {path}")
    return checked(path.read_bytes(), pin, str(path))


@dataclass(frozen=True)
class Module:
    module: str
    commit: str
    path: str
    source: str
    object: str

    @property
    def stem(self) -> str:
        return self.module.replace(".", "/")


def inventory() -> list[Module]:
    modules = [Module(**item) for item in json.loads(pinned(HERE / "sources.json", LOCK))]
    objects = {m.stem + ".olean": m.object for m in modules}
    if len(modules) != 419 or len(objects) != len(modules):
        raise ValueError("wrong scalar module inventory")
    rows = "".join(f"{objects[path]}  {path}\n" for path in sorted(objects))
    checked(rows.encode(), LIBRARY, "object inventory")
    return modules


def reconstruct(repo: Path, modules: list[Module]) -> dict[str, bytes]:
    # Resolve only immutable commits, including overlays outside the Rust base.
    # Read raw blobs, independent of checkout filters, local edits and replacements.
    entries = [(f"{m.commit}:{m.path}", m.source, m.stem + ".lean") for m in modules]
    entries.extend((f"{PROVIDER}:formal/experimental/b1block12/{file}", pin, file)
                   for file, pin in LEAVES.items())
    queries = "".join(f"{key}\n" for key, _, _ in entries)
    batch = BytesIO(subprocess.check_output(
        ["git", "--no-replace-objects", "-C", repo, "cat-file", "--batch"],
        input=queries.encode(), env=dict(os.environ, GIT_NO_LAZY_FETCH="1")))
    sources = {}
    for key, pin, file in entries:
        header = batch.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"missing source blob: {key}")
        data = checked(batch.read(int(header[2])), pin, key)
        if batch.read(1) != b"\n":
            raise ValueError(f"truncated source batch at {key}")
        if file in LEAVES:
            pinned(HERE / file, pin)
        else:
            sources[file] = data
    if batch.read() or len(sources) != len(modules):
        raise ValueError("unexpected source inventory")
    return sources


def check_tree(root: Path, expected: dict[str, str]) -> None:
    """Require precisely the named files, their parents and no indirections."""
    if root.is_symlink() or not root.is_dir():
        raise ValueError(f"missing or indirect directory: {root}")
    directories = {parent for name in expected for parent in Path(name).parents}
    seen = set()
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        name = relative.as_posix()
        if path.is_symlink():
            raise ValueError(f"indirect member: {name}")
        if path.is_dir() and relative in directories:
            continue
        if name not in expected:
            raise ValueError(f"unexpected member: {name}")
        pinned(path, expected[name])
        seen.add(name)
    if seen != expected.keys():
        raise ValueError(f"missing members: {sorted(expected.keys() - seen)}")


def check_tools(lane: Path, lean: Path) -> None:
    pinned(lane, LANE)
    pinned(lane.with_name("lean_guard.py"), GUARD)
    pinned(lean, COMPILER)


def compile_library(out: Path, modules: list[Module], sources: dict[str, bytes],
                    lane: Path, lean: Path) -> None:
    if ":" in str(out):
        raise ValueError("multiple Lean search paths")
    out.mkdir(mode=0o700)
    with TemporaryDirectory(dir=out) as temp:
        src, lib = Path(temp) / "src", Path(temp) / "lib"
        for name, data in sources.items():
            dest = src / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        source_pins = {m.stem + ".lean": m.source for m in modules}
        check_tree(src, source_pins)
        # Keep the checked loader in memory for every cold module. It hashes
        # both Ops sources again in the child before executing either buffer.
        bootstrap = pinned(LOADER, BOOTSTRAP).decode("utf-8")
        for index, m in enumerate(modules, 1):
            name = m.stem + ".lean"
            obj = lib / (m.stem + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            if obj.exists() or obj.is_symlink():
                raise ValueError(f"preexisting object: {m.module}")
            check_tools(lane, lean)
            pinned(src / name, m.source)
            # Match the original B0 stage and the stricter scalar build.
            flags = [] if m.commit == B0 else ["-s65536", "-DwarningAsError=true"]
            start = monotonic()
            subprocess.run([Path(sys.executable).resolve(), "-IBS", "-c", bootstrap,
                            lane, LANE, GUARD, "--lean-path", lib, lean,
                            "-j1", "-M16384", *flags, "-o", obj, name], cwd=src, check=True)
            pinned(obj, m.object)
            print(f"checked {index}/{len(modules)} {m.module} {monotonic() - start:.3f}s",
                  flush=True)
        check_tree(src, source_pins)
        check_tree(lib, {m.stem + ".olean": m.object for m in modules})
        check_tools(lane, lean)
        for file, pin in LEAVES.items():
            pinned(HERE / file, pin)
        pinned(HERE / "sources.json", LOCK)
        lib.rename(out / "lib")


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--repo", type=Path, required=True)
    args.add_argument("--lean", type=Path, required=True)
    args.add_argument("--lane", type=Path, required=True)
    mode = args.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="fresh absolute scratch directory for Ops")
    mode.add_argument("--verify-only", action="store_true", help="source and tool checks, no Lean")
    options = args.parse_args()
    lane, lean = options.lane.absolute(), options.lean.absolute()
    check_tools(lane, lean)
    modules = inventory()
    sources = reconstruct(options.repo, modules)
    print(f"source pins OK {len(sources)} modules, two leaves, lock {LOCK}", flush=True)
    if options.out is not None:
        if not options.out.is_absolute():
            args.error("--out requires an absolute path")
        compile_library(options.out, modules, sources, lane, lean)
        print(f"library verified {LIBRARY}", flush=True)


if __name__ == "__main__":
    main()
