"""Experimental Linux installation checks. Every invocation starts empty."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def build(source: Path, out: Path, package: str, target: str, name: str) -> Path:
    if sys.platform != "linux":
        raise RuntimeError("fresh builds run on Linux only")
    target_dir = out / "target"
    target_dir.mkdir()
    subprocess.run(["cargo", "+1.97", "build", "--locked", "--profile", "gate",
                    "-j2", "--target-dir", target_dir, "-p", package, target, name],
                   cwd=source / "spock", check=True)
    folder = target_dir / "gate"
    return (folder / "examples" if target == "--example" else folder) / name


def check(binary: Path, fixture: Path) -> None:
    # Run only the installed executable and the public example, outside the tree.
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        installed = cwd / "bin/spock"
        installed.parent.mkdir()
        shutil.copy2(binary, installed)
        local = cwd / fixture.name
        original = fixture.read_bytes()
        predicate = b"self.x == self.pc.len()"
        if original.count(predicate) != 1:
            raise ValueError("lost-update control changed")
        def invoke(model: str) -> tuple[int, dict]:
            result = subprocess.run([installed, "check", "--json", "--no-cache", "--ignore-expect",
                                     "--workers", "1", "--model", model, fixture.name],
                                    cwd=cwd, capture_output=True, timeout=60)
            return result.returncode, json.loads(result.stdout)

        local.write_bytes(original)
        for model, code, outcome, states in (
            ("one_proc", 0, {"kind": "ok"}, 3),
            ("two_procs", 12, {"kind": "invariant", "name": "State::no_lost_update"}, 12),
        ):
            exit_code, report = invoke(model)
            if (exit_code, report["model"], report["outcome"], report["distinct"]) != (
                    code, model, outcome, states):
                raise ValueError(f"unexpected installed result for {model}, exit {exit_code}")
            print(f"{model}: exit {code}, {outcome['kind']}, {states} distinct states")
        # Removing the invariant's condition must remove the counterexample.
        local.write_bytes(original.replace(predicate, b"true"))
        exit_code, report = invoke("two_procs")
        if (exit_code, report["model"], report["outcome"]) != (0, "two_procs", {"kind": "ok"}):
            raise ValueError("unchanged verdict under vacuous invariant")
        print("two_procs with vacuous invariant: exit 0, ok")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[3]
    with TemporaryDirectory() as temp:
        if sys.argv[1:] == ["build"]:
            executable = build(root, Path(temp), "spock-cli", "--bin", "spock")
        else:
            executable = Path(sys.argv[1])
        check(executable, root / "spock/specs/lost_update.spock")
