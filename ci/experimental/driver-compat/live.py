"""One guarded host test. Not an installer, checker, or CLI entry point."""
from __future__ import annotations

import argparse
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
LEAVES = ROOT / "formal/experimental/driver-compat"
FROZEN = "cd26ecc945029b9f5f5d86f511768581bd6c6051"
BASE = "733ba0f74eebcf96a1d21000683a29586644240d"
SOURCE = "vrai.b0-source/1"
RECORD = "vrai.recording/1"
HALT = "vrai.deadlock/1"
ENDPOINTS = {SOURCE: "Source", RECORD: "Recording", HALT: "Halt", None: "SelectInput"}
FILTER = re.compile(r"token|bearer|secret|password|_KEY", re.I)


def require(ok: bool, why: str) -> None:
    if not ok:
        raise RuntimeError(why)


def log(raw: bytes) -> None:
    for line in raw.decode(errors="replace").splitlines():
        if not FILTER.search(line):
            print(line, flush=True)


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


@dataclass(frozen=True)
class Installation:
    root: Path
    seal: str
    source: bool

    def check(self) -> Path:
        checker = self.root / "checker"
        raw = (checker / "manifest.json").read_bytes()
        require(digest(raw) == self.seal == (self.root / "seal").read_text().strip(),
                "installation differs from independently supplied seal")
        manifest = json.loads(raw)
        expected = {checker / "manifest.json"}
        for name, value in manifest["hashes"].items():
            path = checker / name
            if not Path(name).is_absolute():
                expected.add(path)
            require(not path.is_symlink() and digest(path.read_bytes()) == value,
                    f"changed installation file {path.name}")
        actual = set()
        for path in checker.rglob("*"):
            require(not path.is_symlink(), "installation symlink")
            if path.is_file():
                actual.add(path)
        require(actual == expected, "unexpected checker files")
        ref, label = (FROZEN, "SOURCE_PIN") if self.source else (BASE, "PIN")
        stage = git("show", f"{ref}:formal/experimental/f0029/rust_search_stage.py").decode()
        pin = (checker / "sources.sha256").read_text().strip()
        require(f'{label} = "{pin}"' in stage.splitlines(), "unexpected source profile")
        lean = Path((checker / "tools").read_text().strip())
        require(lean.is_absolute() and str(lean) in manifest["hashes"], "missing Lean pin")
        require(self.source == ("deadlock_replay" not in manifest), "wrong replay profile")
        return lean


@dataclass(frozen=True)
class Library:
    guard: Path
    installation: Installation
    scratch: Path
    lean: Path

    def invoke(self, cwd: Path, name: str, build: bool = False) -> subprocess.CompletedProcess[bytes]:
        modules = self.installation.root / "checker/modules"
        command = [sys.executable, "-B", str(self.guard / "lane_lean.py"), "--lean-path",
                   f"{self.scratch}:{modules}", str(self.lean), "-j1"]
        if build:
            command += ["-o", name + ".olean"]
        require(self.installation.check() == self.lean, "tool changed before check")
        run = subprocess.run([*command, name + ".lean"], cwd=cwd, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=False)
        require(self.installation.check() == self.lean, "tool changed after check")
        return run

    def compile(self) -> None:
        self.scratch.mkdir()
        for name in (["Boundary", "Selection", "Preflight"] if self.installation.source else ["Boundary"]):
            shutil.copyfile(LEAVES / f"{name}.lean", self.scratch / f"{name}.lean")
            run = self.invoke(self.scratch, name, True)
            if run.returncode:
                log(run.stdout)
                raise RuntimeError(f"{name} failed")


def probe_manifest(frozen: Library, base: Library) -> bytes:
    """Private checker inventory. Neither installed manifest is modified."""
    hashes = {p.name: digest(p.read_bytes()) for p in LEAVES.glob("*.lean")}
    for label, library in (("base", base), ("frozen", frozen)):
        hashes[label] = library.installation.seal
        for path in library.scratch.iterdir():
            require(path.is_file() and not path.is_symlink(), "unexpected module path")
            hashes[f"{label}/{path.name}"] = digest(path.read_bytes())
    return json.dumps(hashes, sort_keys=True).encode()


def request(directory: Path, frozen: Library, base: Library, calls: list[str], manifest: bytes) -> None:
    require(probe_manifest(frozen, base) == manifest, "stale probe manifest")
    job = json.loads((directory / "ready").read_bytes())
    provider, fault = job["provider"], job["fault"]
    leaf = ENDPOINTS[provider]
    library = base if provider == HALT else frozen
    packet = (directory / "packet.json").read_bytes()
    (directory / "input").write_text(digest(packet))
    body = (LEAVES / f"{leaf}.lean").read_text()
    require(digest(body.encode()) == json.loads(manifest)[f"{leaf}.lean"], "stale leaf")
    if fault:
        require(provider == SOURCE, "unexpected proof fault")
        # Fail elaboration after the real provider has written a well-formed proposal.
        body += "\nexample : Pillar.Issuer.source = Pillar.Issuer.recording := by rfl\n"
    (directory / f"{leaf}.lean").write_text(body)
    if provider is not None:
        calls.append(provider)
    run = library.invoke(directory, leaf)
    require(probe_manifest(frozen, base) == manifest
            and (directory / f"{leaf}.lean").read_bytes() == body.encode(), "probe changed")
    proposal = directory / "proposal.json"
    budget = (provider is None and run.returncode == 1 and b"B0 budget exhausted:" in run.stdout
              and b".packet" in run.stdout and b"128 127" in run.stdout)
    if run.returncode and not budget and not fault:
        log(run.stdout)
        raise RuntimeError(f"{leaf} failed")
    if fault:
        if (run.returncode != 1 or b"rfl" not in run.stdout or not proposal.is_file()
                or b"Issuer.source" not in run.stdout or b"Issuer.recording" not in run.stdout):
            log(run.stdout)
            raise RuntimeError("did not reach the intended failing proof")
    require(proposal.is_file() != budget and not (directory / "claim.json").exists(),
            "unexpected result files")
    require((directory / "packet.json").read_bytes() == packet, "packet changed")
    response = b"" if budget else proposal.read_bytes()
    (directory / "response").write_bytes(response)
    status = dict(exit=run.returncode, provider=provider, digest=digest(response), budget=budget)
    print(f"{leaf} attempt={int(provider is not None)} fault={fault} budget={budget} "
          f"exit={run.returncode} input={digest(packet)} response={digest(response)}", flush=True)
    (directory / "status").write_text(json.dumps(status))
    (directory / "status").rename(directory / "done")


def workspace(root: Path, *, scalar: bool = False) -> Path:
    # Link the test only in a clean throwaway export. Existing --include-ignored
    # suites and the compiled production module graph must remain unchanged.
    with subprocess.Popen(["git", "archive", "HEAD", "spock", "tools/spock"],
                          cwd=ROOT, stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "-xf", "-", "-C", root], stdin=archive.stdout, check=True)
        require(archive.wait() == 0, "test export failed")
    crate = root / "spock/crates/spock"
    search = crate / "src/certified_strict/search"
    tests = search / "packet/tests/pillar"
    subprocess.run(["git", "apply", str(tests / "frozen.patch")], cwd=root, check=True)
    shutil.copyfile(tests / "ticket.rs", search / "ticket.rs")
    fixtures = root / "fixtures"
    fixtures.mkdir()
    if scalar:
        shutil.copy(root / "spock/specs/two_phase_handshake.spock", fixtures)
        return root / "spock"
    for model in ("b0_safe", "b0_bad"):
        file = model + ".spock"
        (fixtures / file).write_bytes(git("show", f"{FROZEN}:spock/crates/spock/tests/fixtures/{file}"))
    for file in (crate / "tests/fixtures/continuation_free.spock",
                 root / "spock/specs/two_phase_handshake.spock",
                 ROOT / "formal/experimental/deadlock/halt.spock"):
        shutil.copy(file, fixtures)
    return root / "spock"


def run_host(root: Path, guard: Path, base: Installation, frozen: Installation) -> None:
    require(not git("status", "--porcelain"), "use a clean candidate checkout")
    work = workspace(root)
    main = Library(guard, base, root / "main", base.check())
    b0 = Library(guard, frozen, root / "frozen", frozen.check())
    require(main.lean == b0.lean, "toolchain mismatch")
    print(f"head={git('rev-parse', 'HEAD').decode().strip()} base={base.seal} b0={frozen.seal}")
    main.compile()
    b0.compile()
    manifest = probe_manifest(b0, main)
    calls: list[str] = []
    index = run_parent(root, work, guard, base, manifest,
                       lambda directory: request(directory, b0, main, calls, manifest))
    require(index == 12 and calls == [SOURCE, SOURCE, SOURCE, RECORD, HALT], "dispatch ledger differs")
    require(probe_manifest(b0, main) == manifest, "final probe manifest changed")
    require(not list(root.glob("*/claim.json")), "unexpected issuance")
    base.check()
    frozen.check()


def run_parent(root: Path, work: Path, guard: Path, base: Installation, manifest: bytes,
               serve: Callable[[Path], None], *, scalar: bool = False) -> int:
    (root / "probe-manifest.json").write_bytes(manifest)
    print(f"probe manifest={digest(manifest)}", flush=True)
    env = dict(os.environ, VRAI_B3_INSTALL=str(base.root), VRAI_B3_SEAL=base.seal,
               PILLAR_SCRATCH=str(root), PILLAR_MANIFEST=digest(manifest), RUST_MIN_STACK="33554432")
    env.pop("VRAI_CAPTURE", None)
    env.pop("PILLAR_B1_SEAL", None)
    if scalar:
        env["PILLAR_B1_SEAL"] = digest(manifest)
    command = [sys.executable, "-B", str(guard / "cargo_guard.py"), str(work), "--", "test",
               "-p", "spock-cli", "--bin", "spock", "--features", "experimental-rust-evidence",
               "pillar::controls::scalar::" if scalar else "pillar::controls::isolated_dispatch",
               "--", "--test-threads=1", "--nocapture"]

    index = 0
    output = root / "rust.log"
    with output.open("wb") as stream, subprocess.Popen(
        command, env=env, stdout=stream, stderr=subprocess.STDOUT
    ) as cargo:
        while cargo.poll() is None:
            directory = root / str(index)
            if (directory / "ready").exists():
                try:
                    serve(directory)
                except BaseException:
                    (directory / "abort").touch()
                    raise
                index += 1
            try:
                cargo.wait(timeout=0.1)
            except subprocess.TimeoutExpired:
                pass
    log(output.read_bytes())
    passed = 2 if scalar else 1
    require(cargo.returncode == 0 and f"test result: ok. {passed} passed".encode() in output.read_bytes(),
            "Rust control failed")
    return index


def private_export() -> TemporaryDirectory[str]:
    # The fleet guard accepts private checkouts under /private/tmp on macOS.
    return TemporaryDirectory(prefix="pillar-", dir="/tmp")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("guard", type=Path)
    parser.add_argument("base", type=Path)
    parser.add_argument("base_seal")
    parser.add_argument("frozen", type=Path)
    parser.add_argument("frozen_seal")
    args = parser.parse_args()
    try:
        with private_export() as scratch:
            run_host(Path(scratch).resolve(), args.guard.resolve(),
                     Installation(args.base.resolve(), args.base_seal, False),
                     Installation(args.frozen.resolve(), args.frozen_seal, True))
    except BaseException:
        print("FAIL", flush=True)
        raise
    print("PASS", flush=True)
