"""Block 12 private profile of the strict Rust parent. No installer or receipt writer."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live
from live import digest, git, require

PROVIDER = "02cabdba38586cd56664026cc72b27af21a72d19"
LIBRARY = "50f7d26860232f6ae48180fff3e791d59ea6192710a3418dd92e7b762cbce234"
LEAN = "c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de"
CONTRACT = "vrai.b1-source/1"
TRIALS = ["clean", "clean", "identity", "stale", "proof"]
STUCK = b"""struct S { x: Int, y: Int, }

impl S {
    action init() -> S { S { x: 0, y: 0 } }
    action next(self) -> S { require self.x < 1; S { ..self, x: 1 } }
    fn inv(self) -> Bool { true }
}
model probe { init = S::init; next = S::next; invariants = [S::inv]; }
"""


def read(path: Path) -> bytes:
    require(path.is_file() and not path.is_symlink(), f"missing or indirect {path.name}")
    return path.read_bytes()


def objects(lib: Path) -> str:
    rows = []
    for path in sorted(lib.rglob("*"), key=lambda p: p.relative_to(lib).as_posix()):
        require(not path.is_symlink(), "indirect library input")
        if path.is_dir():
            continue
        require(path.suffix == ".olean" and path.stem not in {"B1Select", "B1Provider", "B1Emit"},
                "unexpected library member")
        rows.append(f"{digest(read(path))}  {path.relative_to(lib).as_posix()}\n")
    require(len(rows) == 419, "incomplete isolated library")
    return digest("".join(rows).encode())


def leaf(name: str) -> bytes:
    if name == "B1Select":
        return git("show", "HEAD:formal/experimental/driver-compat/B1Select.lean")
    return git("show", f"{PROVIDER}:formal/experimental/b1block12/{name}.lean")


@dataclass(frozen=True)
class Profile:
    guard: Path
    base: live.Installation
    lib: Path

    def seal(self) -> bytes:
        lean = self.base.check()
        require(digest(read(lean)) == LEAN, "wrong Lean")
        require(":" not in str(self.lib), "multiple library paths")
        require(objects(self.lib) == LIBRARY, "wrong B1 library")
        hashes = {key: digest(leaf(key)) for key in ("B1Select", "B1Provider", "B1Emit")}
        hashes.update(base=self.base.seal, lib=LIBRARY, lean=LEAN, contract=CONTRACT,
                      provider=PROVIDER, host=digest(read(Path(__file__))))
        for tool in ("spock", "surface_ast_dump", "build.txt"):
            hashes[tool] = digest(read(self.base.root / tool))
        return json.dumps(hashes, sort_keys=True).encode()

    def phase(self, cwd: Path, name: str, source: bytes, seal: bytes) -> subprocess.CompletedProcess[bytes]:
        require(self.seal() == seal, "changed pre-launch inputs")
        path = cwd / (name + ".lean")
        with path.open("xb") as stream:
            stream.write(source)
        modules = str(self.lib)
        if name == "B1Emit":
            modules += f":{cwd}"
        args = [sys.executable, "-B", str(self.guard / "lane_lean.py"), "--lean-path",
                modules, str(self.base.check()), "-j1", "-M16384", "-s65536", "-DwarningAsError=true"]
        if name == "B1Provider":
            args += ["-o", "B1Provider.olean"]
        start = monotonic()
        run = subprocess.run([*args, path.name], cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"{name} exit={run.returncode} elapsed={monotonic()-start:.2f}s", flush=True)
        require(self.seal() == seal and read(path) == source, "changed checker inputs")
        if run.returncode:
            live.log(run.stdout)
        return run


def attempt(profile: Profile, cwd: Path, seal: bytes, challenge: str,
            packet: bytes, expected: bytes) -> tuple[int, bytes]:
    # Negative interventions occur inside a fresh checker directory only.
    provider = leaf("B1Provider")
    emit = leaf("B1Emit")
    if challenge == "identity":
        value = json.loads(packet)
        for key in ("requested", "observed", "origin"):
            if value[key] is not None:
                value[key]["run"] = "0" * 64
        packet = json.dumps(value, separators=(",", ":")).encode()
    elif challenge == "stale":
        mark = b"def second : Stage := stageRead%"
        require(provider.count(mark) == 1, "unrecognized quotation")
        edit = 'run_cmd do\n  IO.FS.writeFile "packet.json" ((← IO.FS.readFile "packet.json") ++ " ")\n'
        provider = provider.replace(mark, edit.encode() + mark)
    elif challenge == "proof":
        emit += b"\nexample : (0 : Nat) = 1 := by rfl\n"
    else:
        require(challenge == "clean", "unknown intervention")
    (cwd / "packet.json").write_bytes(packet)
    (cwd / "expected.json").write_bytes(expected)
    (cwd / "input").write_text(digest(packet))
    phase = profile.phase(cwd, "B1Provider", provider, seal)
    require(read(cwd / "expected.json") == expected and read(cwd / "input") == digest(packet).encode(),
            "provider inputs changed")
    require(read(cwd / "packet.json") == packet + (b" " if challenge == "stale" else b""),
            "unexpected packet mutation")
    require(not any((cwd / n).exists() for n in ("checked.packet", "proposal.json", "claim.json")),
            "output before proof")
    obj = cwd / "B1Provider.olean"
    if challenge in ("identity", "stale"):
        diagnostic = b"strict observation" if challenge == "identity" else b"kernel"
        require(phase.returncode == 1 and diagnostic in phase.stdout and not obj.exists(),
                "missing intended proof rejection")
        return phase.returncode, b""
    require(phase.returncode == 0, "proof rejected")
    proof = digest(read(obj))
    result = profile.phase(cwd, "B1Emit", emit, seal)
    require(read(cwd / "input") == digest(packet).encode() and read(cwd / "packet.json") == packet
            and read(cwd / "expected.json") == expected, "emitter inputs changed")
    require(digest(read(obj)) == proof and read(cwd / "checked.packet") == packet,
            "object or quoted bytes changed")
    proposal = read(cwd / "proposal.json")
    require(b"provider checked " in result.stdout and proposal, "missing audited proposal")
    if challenge == "proof":
        require(result.returncode == 1 and b"rfl" in result.stdout, "missing post-proposal failure")
        # Retain the error only. No failed proposal crosses the parent boundary.
        return result.returncode, b""
    require(result.returncode == 0, "emit failed")
    return 0, proposal


def serve(directory: Path, profile: Profile, seal: bytes, calls: list[str]) -> None:
    job = json.loads(read(directory / "ready"))
    packet = read(directory / "packet.json")
    provider = job["provider"]
    require(job["fault"] is False, "mixed profile")
    (directory / "input").write_text(digest(packet))
    with live.private_export() as temp:
        cwd = Path(temp).resolve()
        if provider is None:
            require(set(job) == {"provider", "fault"}, "unexpected selector instructions")
            (cwd / "packet.json").write_bytes(packet)
            selector = profile.phase(cwd, "B1Select", leaf("B1Select"), seal)
            require(selector.returncode == 0 and read(cwd / "packet.json") == packet,
                    "failed or substituted preflight")
            response = read(cwd / "proposal.json")
            code = 0
        else:
            require(provider == CONTRACT and len(calls) < len(TRIALS)
                    and job["challenge"] == TRIALS[len(calls)], "unassigned provider or retry")
            expected = read(directory / "expected.json")
            calls.append(job["challenge"])
            code, response = attempt(profile, cwd, seal, calls[-1], packet, expected)
            if code == 0:
                (directory / "checked.packet").write_bytes(read(cwd / "checked.packet"))
                (directory / "proposal.json").write_bytes(response)
        require(not list(cwd.rglob("claim.json")), "unexpected issuance")
    require(read(directory / "packet.json") == packet and profile.seal() == seal,
            "changed capture or installation")
    (directory / "response").write_bytes(response)
    status = dict(exit=code, provider=provider, digest=digest(response), budget=False)
    print(f"job={directory.name} provider={provider} attempts={int(provider is not None)} "
          f"input={digest(packet)} response={digest(response)} exit={code}", flush=True)
    (directory / "status").write_text(json.dumps(status))
    (directory / "status").rename(directory / "done")


def run(profile: Profile) -> None:
    require(not git("status", "--porcelain"), "use a clean candidate checkout")
    seal = profile.seal()
    print(f"head={git('rev-parse', 'HEAD').decode().strip()} provider={PROVIDER} "
          f"base={profile.base.seal} library={LIBRARY}", flush=True)
    with live.private_export() as scratch:
        root = Path(scratch).resolve()
        work = live.workspace(root, scalar=True)
        fixtures = root / "fixtures"
        (fixtures / "orbit.spock").write_bytes(git("show", f"{PROVIDER}:formal/experimental/b1block11/orbit.spock"))
        (fixtures / "die_hard.spock").write_bytes(read(work / "specs/die_hard.spock"))
        (fixtures / "probe.spock").write_bytes(STUCK)
        calls: list[str] = []
        count = live.run_parent(root, work, profile.guard, profile.base, seal,
                                lambda path: serve(path, profile, seal, calls), scalar=True)
        require(count == 12 and calls == TRIALS, "unexpected parent ledger")
        require(not list(root.rglob("claim.json")) and profile.seal() == seal,
                "issuance or changed installation")
        print("selectors=7 provider_attempts=5 clean=2 challenged=3 predispatch_refusals=2 claims=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("guard", type=Path)
    parser.add_argument("base", type=Path)
    parser.add_argument("base_seal")
    parser.add_argument("lib", type=Path)
    args = parser.parse_args()
    start = monotonic()
    try:
        run(Profile(args.guard.resolve(), live.Installation(args.base.resolve(), args.base_seal, False),
                    args.lib.resolve()))
    except BaseException:
        print(f"FAIL elapsed={monotonic()-start:.2f}s", flush=True)
        raise
    print(f"PASS elapsed={monotonic()-start:.2f}s", flush=True)
