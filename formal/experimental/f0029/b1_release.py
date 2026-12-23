"""Private #602 Block 12 installation on the designated serial Ops host.

The reviewed parent and two component commits, including the raw Git objects
named in sources.json, are required locally. The build reconstructs both
libraries in isolation. The older scalar evaluator belongs only to b1/lib.
The streaming foundation and its original deadlock opt-in remain separate.
OPS-96 is checked read-only and supplies no files to this installation.

Ops provisions and protects the exact canonical external paths in the pin file.
Python, stock Lean and the shared lane_lean/lean_guard pair remain prerequisites
for the life of this private installation. Never relocate or copy the guards.
Their directory owns the shared admission locks. The /1 and /2 launcher and
the embedded /3 selector, provider and emitter use one source bootstrap. It
checks both buffers before executing either, binds the guard in memory and
preserves both canonical filenames. Python's bytecode cache and import search
do not select either guard. The compiled checker digest binds paths and bytes
to report tool identity. Python and its standard library, stock Lean and host
custody during execution remain prerequisites. This is a private build only.

Both private cold builds use this same bootstrap for every module. Builder
digests are pinned before use and rechecked at readback. Standalone B3,
the retained diagnostics and the frozen OPS-96 installation are unchanged.

Preserve the cold build directory with rustc dependency evidence and record
the build.json digest independently for verify. No search or activation here.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROVIDER = HERE.parent / "b1provider"
SELECTOR = HERE.parent / "driver-compat/B1Select.lean"
BOOTSTRAP = ROOT / "spock/crates/spock/src/certified_strict/search/checker/guard_source.py"
PINS = json.loads((HERE / "b1_release_pins.json").read_bytes())
BUILDERS = {"foundation": HERE / "rust_search_stage.py", "provider": PROVIDER / "build.py"}


def check_builders() -> None:
    for name, path in BUILDERS.items():
        if (not path.is_file() or path.resolve() != path
                or sha256(path.read_bytes()).hexdigest() != PINS["builders"][name]):
            raise ValueError(f"unexpected {name} builder")


check_builders()
BASE = runpy.run_path(str(BUILDERS["foundation"]))
B1 = runpy.run_path(str(BUILDERS["provider"]))
SourceGuard = BASE["SourceGuard"]
digest, require, pinned = BASE["digest"], BASE["require"], B1["pinned"]


def git(*args: str) -> str:
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT,
                                   text=True, env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).strip()


def candidate(head: str) -> None:
    parent = PINS["parent"]
    require(git("rev-parse", "HEAD") == head and git("show", "-s", "--format=%P", head) == parent,
            "wrong candidate or parent")
    require(not git("status", "--porcelain", "--ignored", "--untracked-files=all"),
            "release requires a pristine checkout")
    require(set(PINS["components"]) == {"provider", "rust"}, "missing component pin")

    def delta(revision: str) -> set[str]:
        return set(git("diff", "--no-ext-diff", "--name-only", "--no-renames", "-z",
                       parent, revision).removesuffix("\0").split("\0"))

    expected = {str((HERE / file).relative_to(ROOT)) for file in (
        "b1_release.py", "b1_release.just", "b1_release_pins.json", "test_cold_guards.py")}
    expected.update(str(path.relative_to(ROOT)) for path in BUILDERS.values())
    # Only the explicitly pinned build.py may differ from the original provider.
    check_builders()
    git("diff", "--exit-code", "--no-ext-diff", PINS["components"]["provider"], parent,
        "--", "formal/experimental/b1provider")
    rust = PINS["components"]["rust"]
    git("diff", "--exit-code", "--no-ext-diff", rust, head, "--", "spock")
    require(delta(head) == expected, "unexpected assembly delta")


def provisioned(path: Path, expected: Path, pin: str) -> None:
    # lane_lean uses its guard's real parent for shared admission. Even an
    # identical directory installed elsewhere would start an independent pool.
    require(path == expected and path.is_absolute() and path.resolve() == path,
            f"crossed or indirect prerequisite {path}")
    pinned(path, pin)


@dataclass(frozen=True)
class Tools:
    guards: Path
    lean: Path
    python: Path
    rustc: Path

    @property
    def lane(self) -> Path:
        return self.guards / "lane_lean.py"

    def check(self) -> None:
        paths = {"python": self.python, "lean": self.lean, "rustc": self.rustc}
        host = PINS["provisioned"]
        for name, pin in PINS["tools"].items():
            expected = Path(host[name]) if name in paths else Path(host["guards"]) / name
            provisioned(paths.get(name, self.guards / name), expected, pin)


def provider(tools: Tools, out: Path | None = None) -> None:
    check_builders()
    mode = ["--verify-only"] if out is None else ["--out", out]
    subprocess.run([tools.python, "-IB", PROVIDER / "build.py", "--repo", ROOT,
                    "--lane", tools.lane, "--lean", tools.lean, *mode], check=True)


def preflight(tools: Tools) -> None:
    pinned(BOOTSTRAP, PINS["bootstrap"])
    require((B1["BOOTSTRAP"], B1["LANE"], B1["GUARD"], B1["LOADER"]) ==
            (PINS["bootstrap"], PINS["tools"]["lane_lean.py"], PINS["tools"]["lean_guard.py"],
             BOOTSTRAP), "incompatible cold guard pins")
    require(B1["PROVIDER"] == PINS["provider"] and B1["LIBRARY"] == PINS["library"]
            and BASE["PIN"] == PINS["foundation_sources"], "incompatible source pins")
    pinned(PROVIDER / "sources.json", PINS["sources"])
    for name, pin in PINS["leaves"].items():
        pinned(SELECTOR if name == SELECTOR.name else PROVIDER / name, pin)
    ev, = (row for row in B1["inventory"]() if row.module == "SpockIR.Eval")
    require(ev.commit == B1["B0"] and dict(source=ev.source, object=ev.object) ==
            PINS["provider_eval"], "wrong provider evaluator")
    provider(tools)
    with TemporaryDirectory() as folder:
        work = Path(folder)
        edges = BASE["sources"](work, work)
        require(len(edges) == 324, "wrong foundation module count")
        pinned(work / "src/SpockIR/Eval.lean", PINS["foundation_eval"]["source"])
    print("PREFLIGHT PASS foundation=324 provider=419 selector=1 leaves=2", flush=True)


def checked_manifest(root: Path, seal: str) -> dict:
    checker = root / "checker"
    require(not root.is_symlink() and not checker.is_symlink() and
            digest(root / "seal") == sha256((seal + "\n").encode()).hexdigest(),
            "installation seal changed")
    data = json.loads(pinned(checker / "manifest.json", seal))
    files = {"manifest.json": seal}
    for name, pin in data["hashes"].items():
        if Path(name).is_absolute():
            provisioned(Path(name), Path(name), pin)
        else:
            files[name] = pin
    B1["check_tree"](checker, files)
    return data


def receipt_inputs(root: Path, seal: str) -> dict[str, str]:
    checked_manifest(root, seal)
    return {"checker": seal, **{name: digest(root / name) for name in PINS["frozen_tools"]}}


def check_frozen(root: Path) -> None:
    inputs = receipt_inputs(root, PINS["frozen_manifest"])
    require(inputs == dict(PINS["frozen_tools"], checker=PINS["frozen_manifest"]),
            "OPS-96 installation changed")


def library(root: Path) -> dict[str, str]:
    files = {m.stem + ".olean": m.object for m in B1["inventory"]()}
    B1["check_tree"](root, files)
    return {"b1/lib/" + f: pin for f, pin in files.items()}


def source_guard(tools: Tools) -> SourceGuard:
    source = pinned(BOOTSTRAP, PINS["bootstrap"]).decode("utf-8")
    return SourceGuard(tools.python, source, tools.lane,
                       PINS["tools"]["lane_lean.py"], PINS["tools"]["lean_guard.py"])


def guard_command(tools: Tools) -> list[str]:
    return source_guard(tools).command()


def launcher(tools: Tools) -> bytes:
    # The old reader supplies only LEAN_PATH and rejects any compiler stderr.
    # Require exactly one successful lane record, never suppress diagnostics.
    return f"""#!{tools.python} -IBS
import json, os, subprocess, sys
from pathlib import Path
expected = str(Path.cwd()) + ":" + str(Path(__file__).parent / "modules")
if os.environ.get("LEAN_PATH") != expected:
    sys.exit("unsealed module path")
run = subprocess.run([*{guard_command(tools)!r}, "--lean-path",
                      expected, {str(tools.lean)!r}, *sys.argv[1:]], stderr=subprocess.PIPE,
                     env={{"PATH": "/usr/bin:/bin:/usr/sbin:/sbin"}})
if run.returncode:
    sys.stderr.buffer.write(run.stderr)
    sys.exit(1)
guard = json.loads(run.stderr)
if guard["exit"] != 0 or guard["mode"] != "direct" or guard["stop_reason"] is not None:
    sys.exit("guard rejected checker")
""".encode()


def release_record(head: str) -> dict:
    check_builders()
    return dict(candidate=head, pins=PINS, builder=digest(PROVIDER / "build.py"),
                foundation_builder=digest(BUILDERS["foundation"]),
                staging=digest(Path(__file__)))


def validate_install(head: str, tools: Tools, root: Path, final: Path, seal: str) -> None:
    """Recover the OPS-105 manifest exactly after checking every new input."""
    require(seal != PINS["foundation_manifest"], "inherited foundation seal")
    data = checked_manifest(root, seal)
    checker = root / "checker"
    extra = library(checker / "b1/lib")
    extra.update({"b1/" + name: pin for name, pin in PINS["leaves"].items()})
    extra["b1/sources.json"] = PINS["sources"]
    record = json.dumps(release_record(head), sort_keys=True).encode()
    extra["b1/release.json"] = sha256(record).hexdigest()
    extra["guarded-lean"] = sha256(launcher(tools)).hexdigest()
    for name in ("lane_lean.py", "lean_guard.py"):
        extra[str(tools.guards / name)] = PINS["tools"][name]
    hashes = data["hashes"]
    for name, pin in extra.items():
        require(hashes.pop(name, None) == pin, f"missing or wrong checker member {name}")
    require((checker / "tools").read_text() == str(final / "checker/guarded-lean") + "\n"
            and os.access(checker / "guarded-lean", os.X_OK), "wrong guarded launcher")
    hashes["tools"] = sha256((str(tools.lean) + "\n").encode()).hexdigest()
    require(sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()
            == PINS["foundation_manifest"], "foundation inputs changed")
    require((root / "build.txt").read_text().splitlines()[-1] == seal,
            "combined seal absent from toolchain record")


def compiler_record(target: Path, binary: Path, seal: str) -> str:
    # Optimized code need not store the seal as a contiguous ASCII string.
    # Bind rustc's option_env dependency to the exact executable installed.
    deps = [f for f in (target / "gate/deps").glob("spock-*.d")
            if "# env-dep:VRAI_B3_SEAL=" + seal in f.read_text().splitlines()]
    require(len(deps) == 1 and digest(deps[0].with_suffix("")) == digest(binary),
            "compiled CLI lacks combined checker dependency")
    return digest(deps[0])


def compose(head: str, tools: Tools, root: Path, final: Path, lib: Path) -> str:
    # Extend the independently pinned OPS-105 checker. Preserve all /1 and /2
    # inputs except the launcher needed for guarded private execution.
    checker = root / "checker"
    manifest = checked_manifest(root, PINS["foundation_manifest"])
    hashes = manifest["hashes"]
    require(hashes["modules/SpockIR/Eval.olean"] == PINS["foundation_eval"]["object"]
            and manifest["python"] == str(tools.python)
            and hashes[str(tools.lean)] == PINS["tools"]["lean"], "wrong foundation")
    b1 = checker / "b1"
    b1.mkdir()
    hashes.update(library(lib))
    lib.rename(b1 / "lib")
    for name, pin in {**PINS["leaves"], "sources.json": PINS["sources"]}.items():
        shutil.copyfile(SELECTOR if name == SELECTOR.name else PROVIDER / name, b1 / name)
        hashes["b1/" + name] = pin
    release = release_record(head)
    (b1 / "release.json").write_text(json.dumps(release, sort_keys=True))
    hashes["b1/release.json"] = digest(b1 / "release.json")
    for name in ("lane_lean.py", "lean_guard.py"):
        hashes[str(tools.guards / name)] = PINS["tools"][name]
    wrapper = checker / "guarded-lean"
    wrapper.write_bytes(launcher(tools))
    wrapper.chmod(0o700)
    (checker / "tools").write_text(str(final / "checker/guarded-lean") + "\n")
    hashes.update({name: digest(checker / name) for name in ("tools", "guarded-lean")})
    file = checker / "manifest.json"
    file.write_text(json.dumps(manifest, sort_keys=True))
    seal = digest(file)
    require(seal != PINS["foundation_manifest"], "inherited foundation seal")
    (root / "seal").write_text(seal + "\n")
    checked_manifest(root, seal)
    print(f"combined checker {seal}", flush=True)
    return seal


def cargo_env() -> dict[str, str]:
    return {name: os.environ[name] for name in ("PATH", "HOME", "TMPDIR") if name in os.environ}


def component_tests(tools: Tools, target: Path) -> None:
    # Fail before cold library reconstruction. Never run the installed CLI here.
    unit = subprocess.run([tools.python, "-B", tools.guards / "cargo_guard.py", ROOT / "spock", "--",
                           "test", "--locked", "--profile", "gate", "--target-dir", target,
                           "-p", "spock-cli", "--bin", "spock", "--features",
                           "experimental-rust-evidence", "--", "b1::tests::"],
                          env=cargo_env(), stdout=subprocess.PIPE, text=True)
    print(unit.stdout, flush=True)
    unit.check_returncode()
    require("test result: ok. 7 passed; 0 failed;" in unit.stdout, "missing B1 unit tests")


def build_tools(tools: Tools, root: Path, seal: str, target: Path) -> None:
    workspace = ROOT / "spock"
    env = dict(cargo_env(), VRAI_B3_SEAL=seal)
    for name, args in (
        ("examples/surface_ast_dump", ["-p", "spock_types", "--example", "surface_ast_dump",
                                       "--features", "experimental-certified-run"]),
        ("spock", ["-p", "spock-cli", "--bin", "spock", "--features", "experimental-rust-evidence"]),
    ):
        subprocess.run([tools.python, "-B", tools.guards / "cargo_guard.py", workspace, "--",
                        "build", "--locked", "--profile", "gate", "--target-dir", target, *args],
                       check=True, env=env)
        shutil.copy2(target / "gate" / name, root / Path(name).name)
    version = subprocess.check_output([tools.rustc, "-Vv"])
    identity = (digest(workspace / "Cargo.lock") + "  Cargo.lock\n" +
                PINS["foundation_sources"] + "\n" + seal + "\n")
    (root / "build.txt").write_bytes(version + identity.encode())


def build(head: str, tools: Tools, frozen: Path, out: Path) -> None:
    require(out.is_absolute() and out.resolve() == out and ":" not in str(out), "bad build root")
    out.mkdir(mode=0o700)
    root, final = out / "staging", out / "install"
    start = monotonic()
    component_tests(tools, out / "target")
    tested = monotonic()
    tools.check()
    check_builders()
    BASE["install"](root, guard=source_guard(tools))
    checked_manifest(root, PINS["foundation_manifest"])
    foundation_done = monotonic()
    provider(tools, out / "provider")
    provider_done = monotonic()
    seal = compose(head, tools, root, final, out / "provider/lib")
    build_tools(tools, root, seal, out / "target")
    candidate(head)
    tools.check()
    check_frozen(frozen)
    validate_install(head, tools, root, final, seal)
    inputs = receipt_inputs(root, seal)
    seconds = dict(tests=tested - start, foundation=foundation_done - tested,
                   provider=provider_done - foundation_done, total=monotonic() - start)
    report = dict(candidate=head, components=PINS["components"], tools=inputs, pins=PINS,
                  compiler_record=compiler_record(out / "target", root / "spock", seal),
                  manifest_entries=len(checked_manifest(root, seal)["hashes"]), seconds=seconds)
    evidence = out / "build.json"
    with evidence.open("x") as file:
        json.dump(report, file, sort_keys=True, indent=2)
    root.rename(final)
    print(f"BUILD PASS {head} evidence {digest(evidence)} {seconds}", flush=True)


def verify(head: str, tools: Tools, out: Path, expected: str) -> None:
    path = out / "build.json"
    pinned(path, expected)
    report = json.loads(path.read_bytes())
    require(report["candidate"] == head and report["components"] == PINS["components"],
            "evidence for a different candidate")
    root = out / "install"
    seal = report["tools"]["checker"]
    require(seal != PINS["foundation_manifest"] and
            receipt_inputs(root, seal) == report["tools"], "release tool identity changed")
    require(compiler_record(out / "target", root / "spock", seal) == report["compiler_record"],
            "compiler evidence changed")
    validate_install(head, tools, root, root, seal)
    print(f"VERIFY PASS {head} checker {seal}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("preflight", "build", "verify"))
    parser.add_argument("head")
    parser.add_argument("guards", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("out", type=Path, nargs="?")
    parser.add_argument("evidence", nargs="?")
    args = parser.parse_args()
    require((args.out is None) == (args.mode == "preflight")
            and (args.evidence is not None) == (args.mode == "verify"), "wrong release arguments")
    candidate(args.head)
    tools = Tools(args.guards, BASE["toolchain"](), Path(sys.executable).resolve(),
                  Path(PINS["provisioned"]["rustc"]))
    tools.check()
    check_frozen(args.frozen)
    if args.mode == "verify":
        verify(args.head, tools, args.out, args.evidence)
        return
    preflight(tools)
    if args.mode == "build":
        build(args.head, tools, args.frozen, args.out)


if __name__ == "__main__":
    main()
